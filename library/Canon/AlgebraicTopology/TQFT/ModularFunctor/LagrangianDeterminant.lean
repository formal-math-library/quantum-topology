import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic
import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.Lemmas.ComplementaryLemmas.PathIntegral.PeriodMap
import Canon.Topology.VectorBundle.Constructions
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Ray
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Homotopy.Path

open Set Topology TensorProduct LinearAlgebra.Projectivization
open scoped Manifold ContDiff

noncomputable section

/-- An lh-surface: a compact Riemann surface `Σ` with boundary, each of whose boundary circles is
parametrised by `S¹`, smoothly and with `Σ` on the left, and carries a label.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
structure LHSurface (L : Type) where
  /-- The underlying surface `Σ`. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [borderedRiemannSurface : BorderedRiemannSurface carrier]
  /-- The boundary circles. -/
  boundaryIndex : Type
  [finite : Finite boundaryIndex]
  /-- The boundary parametrisations `S¹ → Σ`. -/
  param : boundaryIndex → Circle → carrier
  contMDiff_param : ∀ i, ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun t : ℝ => param i (Circle.exp t)
  boundarySpeed_param_pos : ∀ i t,
    0 < BorderedRiemannSurface.boundarySpeed (fun t : ℝ => param i (Circle.exp t)) univ t
  param_injective : ∀ i, Function.Injective (param i)
  param_disjoint : Pairwise fun i j => Disjoint (range (param i)) (range (param j))
  iUnion_range_param : ⋃ i, range (param i) = (𝓡∂ 2).boundary carrier
  /-- The labels of the boundary circles. -/
  label : boundaryIndex → L

variable {L : Type}

instance LHSurface.instTopologicalSpace (S : LHSurface L) : TopologicalSpace S.carrier :=
  S.topologicalSpace

instance LHSurface.instCompactSpace (S : LHSurface L) : CompactSpace S.carrier :=
  S.compactSpace

instance LHSurface.instChartedSpace (S : LHSurface L) :
    ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
  S.chartedSpace

instance LHSurface.instBorderedRiemannSurface (S : LHSurface L) :
    BorderedRiemannSurface S.carrier :=
  S.borderedRiemannSurface

instance LHSurface.instFinite (S : LHSurface L) : Finite S.boundaryIndex :=
  S.finite

/-- A morphism of lh-surfaces: a biholomorphism carrying parametrised labelled circles to
parametrised labelled circles.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
structure LHSurface.Hom (S₁ S₂ : LHSurface L) where
  /-- The underlying diffeomorphism. -/
  toDiffeomorph : S₁.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S₂.carrier
  isBiholomorphism : BorderedRiemannSurface.IsBiholomorphism toDiffeomorph
  map_param : ∀ i, ∃ j, S₂.label j = S₁.label i ∧ ∀ z, toDiffeomorph (S₁.param i z) = S₂.param j z

/-- The underlying homeomorphism of a morphism of lh-surfaces.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
abbrev LHSurface.Hom.toHomeomorph {S₁ S₂ : LHSurface L} (f : S₁.Hom S₂) :
    S₁.carrier ≃ₜ S₂.carrier :=
  f.toDiffeomorph.toHomeomorph

/-- The function `F` is holomorphic on the open set `U` of `Σ`: it is continuous, and at the points
inside `Σ` it is holomorphic in every chart.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-lh-surface. -/
def LHSurface.IsHolomorphicOn (S : LHSurface L) (F : S.carrier → ℂ) (U : Set S.carrier) : Prop :=
  ContinuousOn F U ∧ ∀ e ∈ atlas (EuclideanHalfSpace 2) S.carrier,
    DifferentiableOn ℂ (F ∘ e.symm ∘ EuclideanHalfSpace.ofComplex)
      {z | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target ∩ e.symm ⁻¹' U}

/-- A function `I` of the paths in `Σ` is an abelian integral of the first kind of the closed
surface got from `Σ` by gluing a disc to each boundary circle: it is additive, near every point it
is the difference `F(end) - F(start)` of the values of a holomorphic function, and along each
boundary circle that of the values of a function `G` which is holomorphic on the disc glued to it.
The parametrisations of a circle from the two sides are opposite, so `param i z` is the point `z⁻¹`
of the disc.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
structure LHSurface.IsAbelianIntegral (S : LHSurface L)
    (I : ∀ x y : S.carrier, Path x y → ℂ) : Prop where
  trans : ∀ {x y z} (γ : Path x y) (δ : Path y z), I x z (γ.trans δ) = I x y γ + I y z δ
  exists_primitive : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ F, S.IsHolomorphicOn F U ∧
    ∀ (y z) (γ : Path y z), (∀ t, γ t ∈ U) → I y z γ = F z - F y
  exists_disk : ∀ i, ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (Metric.ball 0 1) ∧
    ∀ (z w) (γ : Path (S.param i z) (S.param i w)), (∀ t, γ t ∈ range (S.param i)) →
      I _ _ γ = G (w⁻¹ : Circle) - G (z⁻¹ : Circle)

/-- An abelian integral of the first kind is additive and has primitives near every point, so it has
a period map on `H₁(Σ; ℝ)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
theorem LHSurface.IsAbelianIntegral.isPathIntegral {S : LHSurface L}
    {I : ∀ x y : S.carrier, Path x y → ℂ} (hI : S.IsAbelianIntegral I) :
    ComplementaryLemmas.IsPathIntegral I where
  trans := hI.trans
  exists_potential x := by
    obtain ⟨U, hU, hx, F, -, h⟩ := hI.exists_primitive x
    exact ⟨U, hU.mem_nhds hx, F, h⟩

/-- The complex vector space of abelian integrals of the first kind.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
def LHSurface.abelianIntegrals (S : LHSurface L) :
    Submodule ℂ (∀ x y : S.carrier, Path x y → ℂ) where
  carrier := {I | S.IsAbelianIntegral I}
  add_mem' := fun {I J} hI hJ =>
    { trans := fun γ δ => by simp only [Pi.add_apply, hI.trans, hJ.trans]; ring
      exists_primitive := fun x => by
        obtain ⟨U, hU, hx, F, ⟨hc, hd⟩, h⟩ := hI.exists_primitive x
        obtain ⟨U', hU', hx', F', ⟨hc', hd'⟩, h'⟩ := hJ.exists_primitive x
        refine ⟨U ∩ U', hU.inter hU', ⟨hx, hx'⟩, F + F',
          ⟨(hc.mono inter_subset_left).add (hc'.mono inter_subset_right), fun e he =>
            ((hd e he).mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩).add
              ((hd' e he).mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2.2⟩)⟩, fun y z γ hγ => ?_⟩
        simp only [Pi.add_apply, h y z γ fun t => (hγ t).1, h' y z γ fun t => (hγ t).2]
        ring
      exists_disk := fun i => by
        obtain ⟨G, hG, h⟩ := hI.exists_disk i
        obtain ⟨G', hG', h'⟩ := hJ.exists_disk i
        refine ⟨G + G', hG.add hG', fun z w γ hγ => ?_⟩
        simp only [Pi.add_apply, h z w γ hγ, h' z w γ hγ]
        ring }
  zero_mem' :=
    { trans := fun _ _ => (add_zero 0).symm
      exists_primitive := fun _ => ⟨univ, isOpen_univ, mem_univ _, 0,
        ⟨continuousOn_const, fun _ _ => differentiableOn_const 0⟩, fun _ _ _ _ => (sub_zero 0).symm⟩
      exists_disk := fun _ => ⟨0, diffContOnCl_const, fun _ _ _ _ => (sub_zero 0).symm⟩ }
  smul_mem' := fun c I hI =>
    { trans := fun γ δ => by simp only [Pi.smul_apply, hI.trans, smul_add]
      exists_primitive := fun x => by
        obtain ⟨U, hU, hx, F, ⟨hc, hd⟩, h⟩ := hI.exists_primitive x
        refine ⟨U, hU, hx, c • F, ⟨hc.const_smul c, fun e he => (hd e he).const_smul c⟩,
          fun y z γ hγ => ?_⟩
        simp only [Pi.smul_apply, h y z γ hγ, smul_sub]
      exists_disk := fun i => by
        obtain ⟨G, hG, h⟩ := hI.exists_disk i
        refine ⟨c • G, hG.const_smul c, fun z w γ hγ => ?_⟩
        simp only [Pi.smul_apply, h z w γ hγ, smul_sub] }

/-- The complex vector space `H₁(Σ; ℝ)/H₁(∂Σ; ℝ)`, the first homology of the closed surface got
from `Σ` by gluing a disc to each boundary circle. Its complex structure is that of the closed
Riemann surface: a class is the linear form which sends an abelian integral of the first kind to its
period.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
def LHSurface.periods (S : LHSurface L) : Type := Module.Dual ℂ S.abelianIntegrals

instance (S : LHSurface L) : AddCommGroup S.periods :=
  inferInstanceAs (AddCommGroup (Module.Dual ℂ S.abelianIntegrals))

instance (S : LHSurface L) : Module ℂ S.periods :=
  inferInstanceAs (Module ℂ (Module.Dual ℂ S.abelianIntegrals))

/-- The quotient map `H₁(Σ; ℝ) → H₁(Σ; ℝ)/H₁(∂Σ; ℝ)`: it sends the class of a loop to the linear
form which integrates along it.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
def LHSurface.periodMap (S : LHSurface L) : realH1 S.carrier →ₗ[ℝ] S.periods where
  toFun x :=
    ({ toFun := fun I => I.2.isPathIntegral.periodMap x
       map_add' := fun I J => by
         have h : (I + J).2.isPathIntegral.periodMap =
             I.2.isPathIntegral.periodMap + J.2.isPathIntegral.periodMap :=
           (I + J).2.isPathIntegral.existsUnique_periodMap.unique
             (fun _ γ => (I + J).2.isPathIntegral.periodMap_loopH1 γ) fun _ γ =>
               congrArg₂ (· + ·) (I.2.isPathIntegral.periodMap_loopH1 γ)
                 (J.2.isPathIntegral.periodMap_loopH1 γ)
         exact LinearMap.congr_fun h x
       map_smul' := fun c I => by
         have h : (c • I).2.isPathIntegral.periodMap = c • I.2.isPathIntegral.periodMap :=
           (c • I).2.isPathIntegral.existsUnique_periodMap.unique
             (fun _ γ => (c • I).2.isPathIntegral.periodMap_loopH1 γ) fun _ γ =>
               congrArg (c • ·) (I.2.isPathIntegral.periodMap_loopH1 γ)
         exact LinearMap.congr_fun h x } : Module.Dual ℂ S.abelianIntegrals)
  map_add' x y := LinearMap.ext fun I => map_add I.2.isPathIntegral.periodMap x y
  map_smul' r x := LinearMap.ext fun I =>
    (map_smul I.2.isPathIntegral.periodMap r x).trans (Complex.coe_smul r _).symm

/-- `Σ` with its boundary circles relabelled by `m`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-modular-functor-4. -/
def LHSurface.relabel (S : LHSurface L) (m : S.boundaryIndex → L) : LHSurface L :=
  { S with label := m }

/-- `e : Σ ≅ Σ₁ ⊔ Σ₂` exhibits `Σ` as the disjoint union of `Σ₁` and `Σ₂`: both inclusions
`Σᵢ → Σ` are smooth and holomorphic, and `e` matches the parametrised labelled circles of `Σ` with
exactly those of `Σ₁` and `Σ₂`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered (Axiom (2.1) for
lh-surfaces).
Catalogue: qt-def-modular-functor-4. -/
def LHSurface.IsDisjointUnionVia (S₁ S₂ S : LHSurface L)
    (e : S.carrier ≃ₜ S₁.carrier ⊕ S₂.carrier) : Prop :=
  (ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (e.symm ∘ Sum.inl) ∧
    BorderedRiemannSurface.IsHolomorphic (e.symm ∘ Sum.inl)) ∧
  (ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (e.symm ∘ Sum.inr) ∧
    BorderedRiemannSurface.IsHolomorphic (e.symm ∘ Sum.inr)) ∧
  (∀ j, (∃ i, S₁.label i = S.label j ∧ ∀ z, e (S.param j z) = .inl (S₁.param i z)) ∨
    ∃ i, S₂.label i = S.label j ∧ ∀ z, e (S.param j z) = .inr (S₂.param i z)) ∧
  (∀ i, ∃ j, ∀ z, e (S.param j z) = .inl (S₁.param i z)) ∧
  ∀ i, ∃ j, ∀ z, e (S.param j z) = .inr (S₂.param i z)

/-- `q : Σ → Σ'` exhibits `Σ'` as `Σ` glued along the involution `τ` of its circles: `q` is a
quotient map identifying exactly `param i z` with `param (τ i) z̄` for `τ i ≠ i` (opposite
parametrisations, as `Σ` lies on the left of each), holomorphic, and the unglued circles of `Σ` are
exactly those of `Σ'`, with their parametrisations.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered (Axiom (2.2) for
lh-surfaces).
Catalogue: qt-def-modular-functor-4. -/
def LHSurface.IsGluingVia (S : LHSurface L) (τ : Equiv.Perm S.boundaryIndex) (S' : LHSurface L)
    (q : S.carrier → S'.carrier) : Prop :=
  Function.Involutive τ ∧ IsQuotientMap q ∧
  (∀ x y, q x = q y ↔ x = y ∨ ∃ i z, τ i ≠ i ∧ x = S.param i z ∧ y = S.param (τ i) z⁻¹) ∧
  BorderedRiemannSurface.IsHolomorphic q ∧
  (∀ j, ∃ i, τ i = i ∧ ∀ z, S'.param j z = q (S.param i z)) ∧
  ∀ i, τ i = i → ∃ j, ∀ z, S'.param j z = q (S.param i z)

/-- The labelings `(l, x, x̂)` of the circles of `Σ` restricting to the labels of `Σ'` on the
unglued circles and with `m (τ i) = m̂ i` on glued pairs.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered (Axiom (2.2) for
lh-surfaces).
Catalogue: qt-def-modular-functor-4. -/
def LHSurface.GluingLabelings [ModularFunctor.LabelSet L] (S : LHSurface L)
    (τ : Equiv.Perm S.boundaryIndex) (S' : LHSurface L) (q : S.carrier → S'.carrier) : Type :=
  {m : S.boundaryIndex → L // (∀ i, τ i ≠ i → m (τ i) = ModularFunctor.LabelSet.dual (m i)) ∧
    ∀ j i, τ i = i → (∀ z, S'.param j z = q (S.param i z)) → m i = S'.label j}

/-- `Σ` is a disk: `Σ ≅ D²` with one boundary circle, onto `∂D²`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered (Axiom (2.5) for
lh-surfaces).
Catalogue: qt-def-modular-functor-4. -/
def LHSurface.IsDisk (S : LHSurface L) : Prop :=
  ∃ (e : S.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) (i : S.boundaryIndex),
    (∀ j, j = i) ∧ range (fun z => (e (S.param i z) : ℂ)) = Metric.sphere 0 1

/-- `Σ` is an annulus: `Σ ≅ S¹ × [0, 1]` with two boundary circles, onto `S¹ × 0` and `S¹ × 1`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered (Axiom (2.6) for
lh-surfaces).
Catalogue: qt-def-modular-functor-4. -/
def LHSurface.IsAnnulus (S : LHSurface L) : Prop :=
  ∃ (e : S.carrier ≃ₜ Circle × unitInterval) (i₀ i₁ : S.boundaryIndex), i₀ ≠ i₁ ∧
    (∀ j, j = i₀ ∨ j = i₁) ∧ range (e ∘ S.param i₀) = univ ×ˢ {0} ∧
    range (e ∘ S.param i₁) = univ ×ˢ {1}

variable [ModularFunctor.LabelSet L]

/-- `e : Σ ≅ Σ'` exhibits `Σ'` as the conjugate surface `-Σ`: `e` is a diffeomorphism,
anti-holomorphic (the conjugate of a holomorphic function on `Σ'` is holomorphic on `Σ`), carrying
each circle `(param i, a)` of `Σ` to a circle `(param j, â)` of `Σ'` with the opposite
parametrisation, `e ∘ param i = param j ∘ (z ↦ z⁻¹)`, and every circle of `Σ'` arises so.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered (Axiom (2.3) for
lh-surfaces).
Catalogue: qt-def-modular-functor-4. -/
def LHSurface.IsConjugateVia (S S' : LHSurface L) (e : S.carrier ≃ₜ S'.carrier) : Prop :=
  ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e.symm ∧
  (∀ (U : Set S'.carrier) (F : S'.carrier → ℂ), IsOpen U → S'.IsHolomorphicOn F U →
    S.IsHolomorphicOn (starRingEnd ℂ ∘ F ∘ e) (e ⁻¹' U)) ∧
  (∀ i, ∃ j, S'.label j = ModularFunctor.LabelSet.dual (S.label i) ∧
    ∀ z, e (S.param i z) = S'.param j z⁻¹) ∧
  ∀ j, ∃ i, ∀ z, e (S.param i z) = S'.param j z⁻¹

/-- A *holomorphic modular functor* (Segal): finite-dimensional complex spaces `E(Σ)` on
lh-surfaces and isomorphisms `E(g)`, functorial, with the analogues for lh-surfaces of the
disjoint union (2.1) and gluing (2.2) axioms (identifications as data, natural and associative),
duality (2.3) (a perfect pairing `E(Σ) ⊗ E(-Σ) → ℂ` and scalars `S(a)`), the empty surface (2.4),
disk (2.5) and annulus (2.6) axioms, stated relationally through `LHSurface.IsDisjointUnionVia`,
`LHSurface.IsGluingVia`, `LHSurface.IsConjugateVia`, `IsDisk`, `IsAnnulus`. The
holomorphic-family axiom (16.1) is not carried (no holomorphic families in the library).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered, axiom (16.1).
Catalogue: qt-def-modular-functor-4. -/
structure HolomorphicModularFunctor (L : Type) [ModularFunctor.LabelSet L] [Finite L] where
  /-- The space `E(Σ)`. -/
  space : LHSurface L → ModuleCat.{0} ℂ
  finiteDimensional : ∀ S, FiniteDimensional ℂ (space S)
  /-- The isomorphism `E(g)`. -/
  map : ∀ {S₁ S₂ : LHSurface L}, S₁.Hom S₂ → space S₁ ≃ₗ[ℂ] space S₂
  map_id : ∀ {S : LHSurface L} (g : S.Hom S), g.toHomeomorph = Homeomorph.refl _ →
    map g = LinearEquiv.refl ℂ _
  map_comp : ∀ {S₁ S₂ S₃ : LHSurface L} (f : S₁.Hom S₂) (g : S₂.Hom S₃) (h : S₁.Hom S₃),
    h.toHomeomorph = f.toHomeomorph.trans g.toHomeomorph → map h = (map f).trans (map g)
  /-- (2.1) The identification `E(Σ) ≅ E(Σ₁) ⊗ E(Σ₂)` for each `e : Σ ≅ Σ₁ ⊔ Σ₂`. -/
  disjointUnion : ∀ {S₁ S₂ S : LHSurface L} (e : S.carrier ≃ₜ S₁.carrier ⊕ S₂.carrier),
    S₁.IsDisjointUnionVia S₂ S e → space S ≃ₗ[ℂ] space S₁ ⊗[ℂ] space S₂
  disjointUnion_naturality : ∀ {S₁ S₂ S T₁ T₂ T : LHSurface L}
    (e : S.carrier ≃ₜ S₁.carrier ⊕ S₂.carrier) (he : S₁.IsDisjointUnionVia S₂ S e)
    (e' : T.carrier ≃ₜ T₁.carrier ⊕ T₂.carrier) (he' : T₁.IsDisjointUnionVia T₂ T e')
    (f₁ : S₁.Hom T₁) (f₂ : S₂.Hom T₂) (f : S.Hom T),
    (∀ z, e' (f.toHomeomorph z) = Sum.map f₁.toHomeomorph f₂.toHomeomorph (e z)) →
    ∀ x, disjointUnion e' he' (map f x) =
      TensorProduct.map (map f₁).toLinearMap (map f₂).toLinearMap (disjointUnion e he x)
  disjointUnion_assoc : ∀ {S₁ S₂ S₃ S₁₂ S₂₃ W : LHSurface L}
    (e₁₂ : S₁₂.carrier ≃ₜ S₁.carrier ⊕ S₂.carrier) (h₁₂ : S₁.IsDisjointUnionVia S₂ S₁₂ e₁₂)
    (e₂₃ : S₂₃.carrier ≃ₜ S₂.carrier ⊕ S₃.carrier) (h₂₃ : S₂.IsDisjointUnionVia S₃ S₂₃ e₂₃)
    (e : W.carrier ≃ₜ S₁₂.carrier ⊕ S₃.carrier) (h : S₁₂.IsDisjointUnionVia S₃ W e)
    (e' : W.carrier ≃ₜ S₁.carrier ⊕ S₂₃.carrier) (h' : S₁.IsDisjointUnionVia S₂₃ W e'),
    (∀ w, Equiv.sumAssoc _ _ _ (Sum.map e₁₂ id (e w)) = Sum.map id e₂₃ (e' w)) → ∀ x,
      TensorProduct.assoc ℂ _ _ _
          (TensorProduct.map (disjointUnion e₁₂ h₁₂).toLinearMap LinearMap.id
            (disjointUnion e h x)) =
        TensorProduct.map LinearMap.id (disjointUnion e₂₃ h₂₃).toLinearMap (disjointUnion e' h' x)
  /-- (2.2) The identification `E(Σ') ≅ ⊕ₓ E(Σ, (l, x, x̂))` for each gluing `q : Σ → Σ'`. -/
  gluing : ∀ {S : LHSurface L} {τ : Equiv.Perm S.boundaryIndex} {S' : LHSurface L}
    (q : S.carrier → S'.carrier), S.IsGluingVia τ S' q →
      space S' ≃ₗ[ℂ] DirectSum (S.GluingLabelings τ S' q) fun m => space (S.relabel m.1)
  gluing_naturality : ∀ {S T S' T' : LHSurface L} {τ : Equiv.Perm S.boundaryIndex}
    {τ' : Equiv.Perm T.boundaryIndex} (q : S.carrier → S'.carrier) (hq : S.IsGluingVia τ S' q)
    (q' : T.carrier → T'.carrier) (hq' : T.IsGluingVia τ' T' q') (f : S'.Hom T')
    (m : S.GluingLabelings τ S' q) (m' : T.GluingLabelings τ' T' q')
    (F : (S.relabel m.1).Hom (T.relabel m'.1)),
    (∀ y, q' (F.toHomeomorph y) = f.toHomeomorph (q y)) →
    ∀ x, gluing q' hq' (map f x) m' = map F (gluing q hq x m)
  gluing_assoc : ∀ {S S₁ S' : LHSurface L} {τ τ₁ : Equiv.Perm S.boundaryIndex}
    {τ₂ : Equiv.Perm S₁.boundaryIndex} (q₁ : S.carrier → S₁.carrier)
    (q₂ : S₁.carrier → S'.carrier) (q : S.carrier → S'.carrier)
    (hq₂ : S₁.IsGluingVia τ₂ S' q₂) (hq : S.IsGluingVia τ S' q),
    (∀ y, q y = q₂ (q₁ y)) →
    ∀ x (m₂ : S₁.GluingLabelings τ₂ S' q₂) (hq₁ : S.IsGluingVia τ₁ (S₁.relabel m₂.1) q₁)
      (m₁ : S.GluingLabelings τ₁ (S₁.relabel m₂.1) q₁) (m : S.GluingLabelings τ S' q)
      (hm : m₁.1 = m.1),
      hm ▸ gluing (S' := S₁.relabel m₂.1) q₁ hq₁ (gluing q₂ hq₂ x m₂) m₁ = gluing q hq x m
  /-- (2.3) The scalars `S(a)`. -/
  dualityScalar : L → ℂˣ
  /-- (2.3) The pairing `⟨·, ·⟩ : E(Σ) ⊗ E(-Σ) → ℂ` for each `e : Σ ≅ -Σ`. -/
  pairing : ∀ {S S' : LHSurface L} (e : S.carrier ≃ₜ S'.carrier), S.IsConjugateVia S' e →
    space S →ₗ[ℂ] space S' →ₗ[ℂ] ℂ
  pairing_bijective : ∀ {S S' : LHSurface L} (e : S.carrier ≃ₜ S'.carrier)
    (he : S.IsConjugateVia S' e), Function.Bijective (pairing e he)
  /-- (2.3)(i) The pairings of `Σ` and `-Σ` are adjoint. -/
  pairing_symm : ∀ {S S' : LHSurface L} (e : S.carrier ≃ₜ S'.carrier)
    (he : S.IsConjugateVia S' e) (he' : S'.IsConjugateVia S e.symm) x y,
    pairing e he x y = pairing e.symm he' y x
  /-- (2.3)(ii) `⟨g_* x, g⁻_* y⟩ = ⟨x, y⟩`. -/
  pairing_map : ∀ {S₁ S₂ S₁' S₂' : LHSurface L} (e₁ : S₁.carrier ≃ₜ S₁'.carrier)
    (he₁ : S₁.IsConjugateVia S₁' e₁) (e₂ : S₂.carrier ≃ₜ S₂'.carrier)
    (he₂ : S₂.IsConjugateVia S₂' e₂) (f : S₁.Hom S₂) (f' : S₁'.Hom S₂'),
    (∀ z, e₂ (f.toHomeomorph z) = f'.toHomeomorph (e₁ z)) →
    ∀ x y, pairing e₂ he₂ (map f x) (map f' y) = pairing e₁ he₁ x y
  /-- (2.3)(iii) Multiplicativity under (2.1). -/
  pairing_disjointUnion : ∀ {S₁ S₂ S S₁' S₂' S' : LHSurface L}
    (d : S.carrier ≃ₜ S₁.carrier ⊕ S₂.carrier) (hd : S₁.IsDisjointUnionVia S₂ S d)
    (d' : S'.carrier ≃ₜ S₁'.carrier ⊕ S₂'.carrier) (hd' : S₁'.IsDisjointUnionVia S₂' S' d')
    (e₁ : S₁.carrier ≃ₜ S₁'.carrier) (he₁ : S₁.IsConjugateVia S₁' e₁)
    (e₂ : S₂.carrier ≃ₜ S₂'.carrier) (he₂ : S₂.IsConjugateVia S₂' e₂)
    (e : S.carrier ≃ₜ S'.carrier) (he : S.IsConjugateVia S' e),
    (∀ z, d' (e z) = Sum.map e₁ e₂ (d z)) → ∀ α₁ α₂ β₁ β₂,
      pairing e he ((disjointUnion d hd).symm (α₁ ⊗ₜ α₂))
          ((disjointUnion d' hd').symm (β₁ ⊗ₜ β₂)) =
        pairing e₁ he₁ α₁ β₁ * pairing e₂ he₂ α₂ β₂
  /-- (2.3)(iv) `⟨⊕ αₓ, ⊕ βₓ⟩ = Σₓ S(x) ⟨αₓ, βₓ⟩` under (2.2), for every choice `C` of one circle
  per glued pair; `r` sends a labeling of `Σ` to the dual labeling of `-Σ`. -/
  pairing_gluing : ∀ {S T S' T' : LHSurface L} {τ : Equiv.Perm S.boundaryIndex}
    {τ' : Equiv.Perm T.boundaryIndex} (q : S.carrier → S'.carrier) (hq : S.IsGluingVia τ S' q)
    (q' : T.carrier → T'.carrier) (hq' : T.IsGluingVia τ' T' q') (e : S.carrier ≃ₜ T.carrier)
    (e' : S'.carrier ≃ₜ T'.carrier) (he' : S'.IsConjugateVia T' e'),
    (∀ y, q' (e y) = e' (q y)) →
    ∀ (r : S.GluingLabelings τ S' q → T.GluingLabelings τ' T' q')
      (hr : ∀ m, (S.relabel m.1).IsConjugateVia (T.relabel (r m).1) e) (C : Set S.boundaryIndex),
      (∀ i, τ i ≠ i → (i ∈ C ↔ τ i ∉ C)) → (∀ i ∈ C, τ i ≠ i) → ∀ α β,
        pairing e' he' α β = ∑ᶠ m, (∏ᶠ i ∈ C, (dualityScalar (m.1 i) : ℂ)) *
          pairing (S := S.relabel m.1) (S' := T.relabel (r m).1) e (hr m) (gluing q hq α m)
            (gluing q' hq' β (r m))
  /-- (2.4) `E(∅) ≅ ℂ`. -/
  emptySurface : ∀ S : LHSurface L, IsEmpty S.carrier → Module.finrank ℂ (space S) = 1
  /-- (2.5) `E(D, a) ≅ ℂ` if `a = 1` and `E(D, a) = 0` otherwise. -/
  disk : ∀ S : LHSurface L, S.IsDisk → ∀ i,
    (S.label i = ModularFunctor.LabelSet.one → Module.finrank ℂ (space S) = 1) ∧
      (S.label i ≠ ModularFunctor.LabelSet.one → Module.finrank ℂ (space S) = 0)
  /-- (2.6) `E(A, (a, b)) ≅ ℂ` if `a = b̂` and `E(A, (a, b)) = 0` otherwise. -/
  annulus : ∀ S : LHSurface L, S.IsAnnulus → ∀ i j, i ≠ j →
    (S.label i = ModularFunctor.LabelSet.dual (S.label j) → Module.finrank ℂ (space S) = 1) ∧
      (S.label i ≠ ModularFunctor.LabelSet.dual (S.label j) → Module.finrank ℂ (space S) = 0)

/-- The identification `φ : S¹ ≅ ∂Δ²` through which boundary circles of lh-surfaces and
le-surfaces are compared: a bijection, continuous in the coordinates of `ℝ³`, and
orientation-preserving (every short counter-clockwise arc of `S¹` goes forward in the standard
orientation `stdPLCircle.IsForward` of `∂Δ²`).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
structure PLCircleEquiv extends Circle ≃ stdPLCircle where
  continuous_coord : Continuous fun z k => (toFun z : Fin (2 + 1) →₀ ℝ) k
  isForward : ∀ s : ℝ, ∃ ε > 0, ∀ t, s < t → t < s + ε →
    (toFun (Circle.exp s)).IsForward (toFun (Circle.exp t))

/-- A positive simplex chart of `Σ`: `x ↦ ψ⁻¹(x₀ w₀ + x₁ w₁ + x₂ w₂)` for a chart `ψ` and a
triangle `(w₀, w₁, w₂)` of the upper half-plane ordered counter-clockwise
(`Im((w₁ - w₀)‾(w₂ - w₀)) > 0`), that is, positive for the complex orientation.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def LHSurface.IsPositiveChart (S : LHSurface L) (c : C(stdPLTriangle, S.carrier)) : Prop :=
  ∃ ψ ∈ atlas (EuclideanHalfSpace 2) S.carrier, ∃ w : Fin (2 + 1) → ℂ,
    0 < (starRingEnd ℂ (w 1 - w 0) * (w 2 - w 0)).im ∧
    ∀ x : stdPLTriangle, c x ∈ ψ.source ∧
      (ψ (c x)).toComplex = ∑ i, (x : Fin (2 + 1) → ℝ) i • w i

/-- `h : Σ → Y` is orientation-preserving from the complex orientation of `Σ` to the orientation
of `Y`: it carries every positive simplex chart of `Σ`, up to isotopy through embeddings, to a
positive simplex chart of `Y`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def LHSurface.IsOrientationPreserving (S : LHSurface L) (Y : ExtendedSurface)
    (h : C(S.carrier, Y.carrier)) : Prop :=
  ∀ c, S.IsPositiveChart c →
    ∃ c', Y.IsPositiveChart c' ∧ Relation.ReflTransGen IsotopicThroughEmbeddings (h.comp c) c'

variable (φ : PLCircleEquiv)

/-- A marked lh-structure `(Σ, h)` on the le-surface `Y`: an orientation-preserving
homeomorphism `h : Σ → Y♭` carrying each parametrised labelled circle of `Σ` to one of `Y`
(circles compared through `φ : S¹ ≅ ∂Δ²`).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
structure LHStructure (Y : LabeledExtendedSurface L) where
  /-- The lh-surface `Σ`. -/
  surface : LHSurface L
  /-- The marking `h : Σ → Y♭`. -/
  marking : surface.carrier ≃ₜ Y.toExtendedSurface.carrier
  isOrientationPreserving :
    surface.IsOrientationPreserving Y.toExtendedSurface ⟨marking, marking.continuous⟩
  map_param : ∀ i, ∃ j, Y.label j = surface.label i ∧
    ∀ z, marking (surface.param i z) = Y.toExtendedSurface.param j (φ.toEquiv z)

variable {φ} {Y Y₁ Y₂ : LabeledExtendedSurface L}

/-- `(Σ₁, h₁) ∼ (Σ₂, h₂)`: a morphism `g : Σ₁ → Σ₂` with `h₂ ∘ g ≃ h₁` rel `∂Σ₁`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def LHStructure.Rel (p q : LHStructure φ Y) : Prop :=
  ∃ g : p.surface.Hom q.surface, Nonempty (ContinuousMap.HomotopyRel
    ⟨q.marking ∘ g.toHomeomorph, q.marking.continuous.comp g.toHomeomorph.continuous⟩
    ⟨p.marking, p.marking.continuous⟩
    ((𝓡∂ 2).boundary p.surface.carrier))

variable (φ Y) in
/-- `C(Y)`, the space of lh-structures on `Y`: marked lh-structures modulo `∼`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-space-of-lh-structures-c-y. -/
def LHStructureSpace : Type 1 := Quot fun p q : LHStructure φ Y => p.Rel q

/-- `Det(Σ) = Λ^top_ℂ (H₁(Σ)/H₁(∂Σ))`, the fibre of `Det(Y)` at `(Σ, h)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
def LHSurface.detLine (S : LHSurface L) : Type := ⋀[ℂ]^(Module.finrank ℂ S.periods) S.periods

/-- `Det(Σ)` is a complex vector space.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
instance (S : LHSurface L) : AddCommGroup S.detLine := inferInstanceAs (AddCommGroup (⋀[ℂ]^_ _))

/-- `Det(Σ)` is a complex vector space.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
instance (S : LHSurface L) : Module ℂ S.detLine := inferInstanceAs (Module ℂ (⋀[ℂ]^_ _))

/-- `Det(Σ)` carries its finite-dimensional vector space topology.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
instance (S : LHSurface L) : TopologicalSpace S.detLine := moduleTopology ℂ _

/-- The topology of `Det(Σ)` is the module topology.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
instance (S : LHSurface L) : IsModuleTopology ℂ S.detLine := ⟨rfl⟩

/-- `Det(Y)`: the fibre `Det(Σ)` over each marked lh-structure `(Σ, h)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-determinant-line-bundle-det-y. -/
abbrev LHStructure.detBundle (p : LHStructure φ Y) : Type := p.surface.detLine

/-- `Det₁(Y)` at `(Σ, h)`: `Det(Σ)/ℝ₊`, the rays of `Det(Σ)` (Mathlib's `Module.Ray`).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-unit-determinant-line-bundle-det1-y-and-its-square. -/
abbrev LHStructure.unitDetBundle (p : LHStructure φ Y) : Type := Module.Ray ℝ p.surface.detLine

/-- `Det₁(Y)²` at `(Σ, h)`: the square `P ×_{S¹, z²} S¹ = P/±1` of `P = Det(Σ)/ℝ₊`, that is
`Det(Σ)/ℝˣ` (Mathlib's `ℙ ℝ`).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-unit-determinant-line-bundle-det1-y-and-its-square. -/
abbrev LHStructure.unitDetSqBundle (p : LHStructure φ Y) : Type := ℙ ℝ p.surface.detLine

/-- The image `W = h_*⁻¹(L_Y)/H₁(∂Σ)` of the lagrangian of `Y` in `H₁(Σ; ℝ)/H₁(∂Σ; ℝ)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-section-det-l-of-det1-y-determined-by-a-maximal-isotropic-su. -/
def LHStructure.lagrangianImage (p : LHStructure φ Y) : Submodule ℝ p.surface.periods :=
  (Y.toExtendedSurface.lagrangian.comap (realH1MapHomeomorph p.marking)).map p.surface.periodMap

/-- `W` is totally real of half dimension: `H₁(Σ; ℝ)/H₁(∂Σ; ℝ)` has finite dimension, `W` spans it
over `ℂ`, and `dim_ℝ W` is its dimension over `ℂ`. (A theorem of the source; taken here as a
hypothesis.)
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-section-det-l-of-det1-y-determined-by-a-maximal-isotropic-su. -/
def LHStructure.IsTotallyReal (p : LHStructure φ Y) : Prop :=
  FiniteDimensional ℂ p.surface.periods ∧
    Submodule.span ℂ (p.lagrangianImage : Set p.surface.periods) = ⊤ ∧
    Module.finrank ℝ p.lagrangianImage = Module.finrank ℂ p.surface.periods

/-- A real basis `a₁, …, a_g` of `W`, which is then a complex basis of the periods.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-section-det-l-of-det1-y-determined-by-a-maximal-isotropic-su. -/
def LHStructure.lagrangianBasis (p : LHStructure φ Y) (hp : p.IsTotallyReal) :
    Module.Basis (Fin (Module.finrank ℂ p.surface.periods)) ℂ p.surface.periods :=
  have := hp.1
  basisOfTopLeSpanOfCardEqFinrank
    (p.lagrangianImage.subtype ∘ Module.finBasisOfFinrankEq ℝ p.lagrangianImage hp.2.2)
    (by
      have hv : Submodule.span ℝ (range (p.lagrangianImage.subtype ∘
          Module.finBasisOfFinrankEq ℝ p.lagrangianImage hp.2.2)) = p.lagrangianImage := by
        rw [range_comp, Submodule.span_image, Module.Basis.span_eq, Submodule.map_top,
          Submodule.range_subtype]
      rw [← Submodule.span_span_of_tower ℝ, hv, hp.2.1])
    (Fintype.card_fin _)

/-- The section `Det(L)` of `Det₁(Y)²`: the class of `a₁ ∧ ⋯ ∧ a_g` modulo `ℝˣ`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-section-det-l-of-det1-y-determined-by-a-maximal-isotropic-su. -/
def LHStructure.detLagrangian (p : LHStructure φ Y) (hp : p.IsTotallyReal) :
    ℙ ℝ p.surface.detLine :=
  Projectivization.mk ℝ (exteriorPower.ιMulti_family ℂ _ (p.lagrangianBasis hp)
      (Set.powersetCard.ofCard (Finset.card_fin _)) : p.surface.detLine)
    ((exteriorPower.ιMulti_family_linearIndependent_ofBasis ℂ _ (p.lagrangianBasis hp)).ne_zero _)

namespace Projectivization

variable {D : Type} [AddCommGroup D] [Module ℂ D]

/-- The circle action on `ℙ ℝ D = Det₁²`: `t` sends `[v]` to `[e^{2it} v]`, so `t = π/2` is a
full turn and the quotient of the universal cover by `πℤ` is `Det₁`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
def rotate (t : ℝ) (y : ℙ ℝ D) : ℙ ℝ D :=
  mk ℝ (Complex.exp (2 * (t : ℂ) * Complex.I) • y.rep)
    (smul_ne_zero (Complex.exp_ne_zero _) y.rep_nonzero)

variable [TopologicalSpace D] [ContinuousSMul ℂ D]

/-- The orbit path `s ↦ [e^{2ist} v]` from `y` to `rotate t y`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
def rotatePath (t : ℝ) (y : ℙ ℝ D) : Path y (rotate t y) where
  toFun s := mk ℝ (Complex.exp (2 * (((s : ℝ) * t : ℝ) : ℂ) * Complex.I) • y.rep)
    (smul_ne_zero (Complex.exp_ne_zero _) y.rep_nonzero)
  continuous_toFun := continuous_quotient_mk'.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := by
    simp only [Icc.coe_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_smul, mk_rep]
  target' := by simp only [Icc.coe_one, one_mul, rotate]

/-- The fibrewise universal cover of `ℙ ℝ D` based at `x₀`: homotopy classes of paths from `x₀`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
def UniversalCover (x₀ : ℙ ℝ D) : Type := Σ y : ℙ ℝ D, Path.Homotopic.Quotient x₀ y

/-- The translation action of `ℝ` on the universal cover: append the orbit path.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
def UniversalCover.translate {x₀ : ℙ ℝ D} (t : ℝ) (a : UniversalCover x₀) : UniversalCover x₀ :=
  ⟨rotate t a.1, a.2.trans (Path.Homotopic.Quotient.mk (rotatePath t a.1))⟩

/-- `Det₁^{-c}`: the universal cover modulo the `ℤ`-action generated by translation by `-π/c`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fractional-power-determinant-line-bundle-det-y-c. -/
def FractionalCircle (c : ℝ) (x₀ : ℙ ℝ D) : Type :=
  Quot fun a b : UniversalCover x₀ => ∃ n : ℤ, b = a.translate (n * (-Real.pi / c))

/-- `Det^{-c}`: the complex line of `Det₁^{-c}`, as functions on the universal cover with
`f(t · a) = e^{2ict} f(a)` (trivial character exactly on `(π/c)ℤ`).
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fractional-power-determinant-line-bundle-det-y-c. -/
def fractionalLine (c : ℝ) (x₀ : ℙ ℝ D) : Submodule ℂ (UniversalCover x₀ → ℂ) where
  carrier := {f | ∀ (t : ℝ) a, f (a.translate t) = Complex.exp (2 * c * t * Complex.I) * f a}
  add_mem' hf hg t a := by simp only [Pi.add_apply, hf t a, hg t a, mul_add]
  zero_mem' t a := by simp only [Pi.zero_apply, mul_zero]
  smul_mem' z f hf t a := by
    simp only [Pi.smul_apply, smul_eq_mul, Set.mem_ofPred_eq] at hf ⊢; rw [hf t a, mul_left_comm]

end Projectivization

/-- The fibrewise universal cover of `Det₁(Y)²` at `(Σ, h)`, based at `Det(L)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fiberwise-universal-cover-of-det1-y-based-at-det-l. -/
abbrev LHStructure.detUniversalCover (p : LHStructure φ Y) (hp : p.IsTotallyReal) : Type :=
  Projectivization.UniversalCover (p.detLagrangian hp)

/-- `Det(Y)^{-c}` at `(Σ, h)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-fractional-power-determinant-line-bundle-det-y-c. -/
abbrev LHStructure.fractionalDet (c : ℝ) (p : LHStructure φ Y) (hp : p.IsTotallyReal) :
    Submodule ℂ (p.detUniversalCover hp → ℂ) :=
  Projectivization.fractionalLine c (p.detLagrangian hp)

variable [Finite L] (E : HolomorphicModularFunctor L)

/-- `E(Y)`: the fibre `E(Σ)` over each marked lh-structure `(Σ, h)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-con-vector-bundle-e-y-over-c-y. -/
def HolomorphicModularFunctor.vacuaBundle (p : LHStructure φ Y) : ModuleCat.{0} ℂ :=
  E.space p.surface

/-- `V(Y)`, the fibre of the flat bundle `E(Y) ⊗ Det(Y)^{-c}` at `(Σ, h)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §16, unnumbered.
Catalogue: qt-def-value-v-y-of-the-reconstructed-pl-modular-functor. -/
abbrev HolomorphicModularFunctor.reconstructedValue (c : ℝ) (p : LHStructure φ Y)
    (hp : p.IsTotallyReal) : Type :=
  E.vacuaBundle p ⊗[ℂ] p.fractionalDet c hp

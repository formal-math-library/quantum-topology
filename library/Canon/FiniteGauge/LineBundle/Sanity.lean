/-
Tests for the line bundle of a group 3-cocycle over the principal bundles on a surface.
-/
import Canon.Bordism.Reverse
import Canon.Bordism.FundamentalChain
import Canon.FiniteGauge.BoundaryAction
import Canon.FiniteGauge.LineBundle
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FiniteGauge.BoundaryAction
import Canon.Lemmas.FiniteGauge.BundleLineFunctor
import Canon.Lemmas.FiniteGauge.CylinderSphere
import Canon.Lemmas.FiniteGauge.LineBundle
import Canon.Lemmas.FiniteGauge.LineBundleTensor
import Canon.Lemmas.FiniteGauge.SectionsColouring
import Canon.Lemmas.FiniteGauge.TransgressionSphere
import Canon.Lemmas.FiniteGauge.TransgressionSphereCubic
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Lemmas.Triangulation.ChainBetween
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Tests for `FiniteGauge.lineBundle`

* The chains homologous to the base cycle are the chains joined to it by a chain between
  cycles, `AlgebraicTopology.ChainBetween`; they are cycles, any two of them differ by a
  boundary, and each of them has the same homologous chains.  On a closed oriented surface the
  chains homologous to a fundamental cycle are the fundamental cycles, the cycles that represent
  the fundamental class.  For the cycle `∑ sign Δ • Δ` of an oriented triangulation they depend
  on the triangulation only through its fundamental class.
* The elements of the line of a bundle change with the cycle by the cochain of the bundle and
  with the choice of points by the prism cochain; they have constant modulus.  The inner product
  is `⟨l, l'⟩ = conj (l S y) * l' S y` for every choice `S` and cycle `y`, and the norm is the
  constant modulus; an element that vanishes at one choice of points and one cycle is zero, so
  that for every space and base cycle the space attached to a bundle has dimension at most one.
* A morphism of bundles acts by transport of structure and preserves the inner product: it is
  unitary.  The sections are the families of elements that the morphisms carry into each other.
* The choice of the base cycle in its class is harmless: the line bundles for two homologous
  base cycles are the same functions, by a natural unitary isomorphism.
* On a surface the line of every bundle has dimension one: evaluation at a choice of points and
  the base cycle is a bijection onto the complex numbers, and there are elements of norm one.
  This holds for a fundamental cycle of a closed oriented surface and for the cycle of an
  oriented triangulation of a surface.  An automorphism of a bundle acts on its line by a phase,
  and a section vanishes at a bundle with an automorphism of phase other than `1`, while every
  element of the line of a bundle whose automorphisms act trivially is the value of a section.
  The line of a bundle over the empty surface has dimension one.
* On the cycle of an oriented triangulation the line bundle is the lattice line bundle
  `FiniteGauge.transgressionLineBundle`, by a natural unitary isomorphism; so is the line bundle
  for any fundamental cycle of a triangulated closed oriented surface.
* For the trivial cocycle the line consists of the constant functions, every automorphism acts
  as the identity, and a section takes one value on each isomorphism class of bundles.
* Inverting the cocycle gives the complex conjugate line, and so does passing to the negative
  of the base cycle, which represents the fundamental class for the opposite orientation.
* Additivity: when a fundamental cycle of a closed oriented surface is the sum of the base
  cycles of two parts, as for a disjoint union, the product of elements of the lines over the
  parts is an element of the line of the surface, and its norm is the product of the norms.
* A value: for the non-trivial normalised `3`-cocycle of the group of order two, some bundle
  over the `2`-sphere has two choices of points between which every element of its line changes
  sign on the cycle of the triangulation.
* A value that is not real, which fixes the direction of the homotopy: for the `3`-cocycle
  `ζ ^ (a * ⌊(b + c) / 3⌋)` of the group of order three, `ζ = exp (2 π i / 3)`, over the
  `2`-sphere, the elements of the line are multiplied by `ζ`, not by its inverse, from a
  continuous section to the section moved by the generator over the vertices `1` and `3`.
* On the closed oriented manifold `S²`, with the fundamental cycle of its triangulation by the
  boundary of the `3`-simplex, the same sign change occurs: the line is not the line of the
  constant functions, although every bundle over the sphere is trivial.
* The source's properties on closed oriented surfaces: the elements are invariant sections
  fixed by one value; bundle morphisms and maps of surfaces carrying fundamental cycle to
  fundamental cycle act isometrically; the reversed surface has the conjugate line, a disjoint
  union the product line and the empty surface the line `ℂ`; for the cocycle `1` all is trivial.
  The bundles over a `3`-manifold with the surface as boundary have an invariant section of
  norm one, the action, so their automorphisms act trivially on the line of the boundary.
* On a closed oriented surface the line bundle is naturally and unitarily the line bundle of
  the nerve in degree `d = 2` (`FiniteGauge.bundleLineFunctor`).
-/

namespace FiniteGauge

universe u v

open CategoryTheory PrincipalBundleB AlgebraicTopology

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {T : TriangulationB X}
  {ω : Γ → Γ → Γ → Circle}

section Cycles

/-- The base chain, among the chains homologous to it, is the chain itself. -/
theorem coe_homologousChains_base (y₀ : singularChain X 2) :
    (homologousChains.base y₀ : singularChain X 2) = y₀ :=
  rfl

/-- The chains homologous to `y₀` are the chains joined to `y₀` by a chain: the chains `y` with
a singular chain from `y₀` to `y`. -/
theorem mem_homologousChains_iff_nonempty_chainBetween (y₀ y : singularChain X 2) :
    y ∈ homologousChains y₀ ↔ Nonempty (ChainBetween y₀ y) :=
  ⟨fun ⟨a, ha⟩ => ⟨⟨a, ha⟩⟩, fun ⟨a⟩ => ⟨a.chain, a.boundary_eq⟩⟩

/-- The chains homologous to a cycle are cycles. -/
theorem singularChainBoundary_eq_zero_of_mem_homologousChains {y₀ : singularChain X 2}
    (hy₀ : singularChainBoundary X 2 y₀ = 0) {y : singularChain X 2}
    (hy : y ∈ homologousChains y₀) : singularChainBoundary X 2 y = 0 := by
  obtain ⟨a, ha⟩ := hy
  have h : y = singularChainBoundary X 3 a + y₀ := eq_add_of_sub_eq ha.symm
  have h1 : singularChainBoundary X 2 (singularChainBoundary X 3 a) = 0 :=
    singularChainBoundary_singularChainBoundary 1 a
  rw [h]
  exact ((singularChainBoundary X 2).map_add _ _).trans (by rw [h1, hy₀, add_zero])

/-- A chain that differs from a chain homologous to `y₀` by a boundary is homologous to `y₀`. -/
theorem add_singularChainBoundary_mem_homologousChains {y₀ y : singularChain X 2}
    (hy : y ∈ homologousChains y₀) (a : singularChain X 3) :
    y + singularChainBoundary X 3 a ∈ homologousChains y₀ := by
  obtain ⟨b, hb⟩ := hy
  exact ⟨b + a, by rw [map_add, hb]; exact sub_add_eq_add_sub _ _ _⟩

/-- Any two chains homologous to `y₀` differ by a boundary. -/
theorem exists_eq_add_singularChainBoundary {y₀ : singularChain X 2}
    (y y' : homologousChains y₀) :
    ∃ a : singularChain X 3, (y' : singularChain X 2) = y + singularChainBoundary X 3 a := by
  obtain ⟨b, hb⟩ := y.2
  obtain ⟨b', hb'⟩ := y'.2
  refine ⟨b' - b, ?_⟩
  rw [map_sub, hb, hb']
  abel

/-- The choice of the base chain in its class is harmless: a chain homologous to `y₀` has the
same homologous chains as `y₀`, so both give the same functions as elements of the lines. -/
theorem homologousChains_eq_of_mem_homologousChains {y₀ y₁ : singularChain X 2}
    (h : y₁ ∈ homologousChains y₀) : homologousChains y₁ = homologousChains y₀ :=
  homologousChains_eq_of_mem h

/-- On a closed oriented surface the chains homologous to a fundamental cycle are the
fundamental cycles: the singular cycles that represent the fundamental class of the surface. -/
theorem homologousChains_eq_setOf_isFundamentalCycle (S : BordismB.ClosedOrientedManifold 2)
    {y₀ : singularChain S.carrier 2} (hy₀ : Manifold.IsFundamentalCycle S.orientation y₀) :
    homologousChains y₀ = {y | Manifold.IsFundamentalCycle S.orientation y} := by
  refine Set.ext fun y => ⟨?_, fun hy => S.exists_boundary_eq_sub hy₀ hy⟩
  rintro ⟨a, ha⟩
  have h := Manifold.IsFundamentalCycle.add_singularChainBoundary hy₀ a rfl
  rwa [ha, add_sub_cancel] at h

/-- The cycle of an oriented triangulation, carried into the space itself by the identity map,
is the chain `∑ sign Δ • Δ` of its triangles. -/
theorem cycle_id_eq_sum (o : T.Orientation 2) :
    o.cycle (ContinuousMap.id X) =
      ∑ s : T.Simplex 2, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ) :=
  o.cycle_id

/-- The choice of the oriented triangulation is harmless: the cycles of two oriented
triangulations of a space with the same fundamental class have the same homologous chains, so
they give the same functions as elements of the lines. -/
theorem homologousChains_cycle_eq_of_fundamentalClass_eq {T' : TriangulationB X}
    (o : T.Orientation 2) (o' : T'.Orientation 2)
    (h : T.fundamentalClass o = T'.fundamentalClass o') :
    homologousChains (o.cycle (ContinuousMap.id X)) =
      homologousChains (o'.cycle (ContinuousMap.id X)) := by
  rw [o.cycle_id, o'.cycle_id]
  exact o.homologousChains_eq_of_fundamentalClass_eq o' h

end Cycles

section Line

variable (y₀ : singularChain X 2) [Fact (singularChainBoundary X 2 y₀ = 0)]

/-- The elements of the line of a bundle change with the cycle by the cochain of the bundle:
`l S y' = ⟨S^*ω, a⟩ * l S y` when `y' = y + ∂a`. -/
theorem lineBundle_obj_apply_add_boundary (hω : groupCohomology.IsMulCocycle₃B ω)
    (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω y₀).obj P)
    (S : ∀ x, P.proj ⁻¹' {x}) (y y' : homologousChains y₀) (a : singularChain X 3)
    (h : (y' : singularChain X 2) = y + singularChainBoundary X 3 a) :
    (l : P.line ω y₀).1 S y' =
      ((Additive.toMul (Finsupp.linearCombination ℤ (P.charCochain S ω) a) : Circle) : ℂ) *
        (l : P.line ω y₀).1 S y :=
  (l : P.line ω y₀).2.1 S y y' a h

/-- The law of the cycles for the chains between cycles: along a chain `a` from `y` to `y'` the
elements of the line are multiplied by the value on `a` of the cochain of the bundle. -/
theorem lineBundle_obj_apply_of_chainBetween (hω : groupCohomology.IsMulCocycle₃B ω)
    (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω y₀).obj P)
    (S : ∀ x, P.proj ⁻¹' {x}) (y y' : homologousChains y₀)
    (a : ChainBetween (y : singularChain X 2) y') :
    (l : P.line ω y₀).1 S y' =
      ((Additive.toMul (Finsupp.linearCombination ℤ (P.charCochain S ω) a.chain) : Circle) : ℂ) *
        (l : P.line ω y₀).1 S y :=
  lineBundle_obj_apply_add_boundary y₀ hω P l S y y' a.chain
    (by rw [a.boundary_eq, add_sub_cancel])

/-- The elements of the line of a bundle change with the choice of points by the prism cochain:
`l S' y = ⟨θ(S, S'), y⟩ * l S y`. -/
theorem lineBundle_obj_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω y₀).obj P) (S S' : ∀ x, P.proj ⁻¹' {x})
    (y : homologousChains y₀) :
    (l : P.line ω y₀).1 S' y =
      ((Additive.toMul (Finsupp.linearCombination ℤ (P.prismCochain ω S S') y) : Circle) : ℂ) *
        (l : P.line ω y₀).1 S y :=
  (l : P.line ω y₀).2.2 S S' y

/-- On the cycle of an oriented triangulation the elements of the line change with the choice
of points by the transgression phase of the triangulation, the product of the prism weights of
its triangles with their signs. -/
theorem lineBundle_obj_apply_cycle (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) (P : PrincipalBundleB Γ X)
    (l : (cycleLineBundle ω hω (o.cycle (ContinuousMap.id X))).obj P) (S S' : ∀ x, P.proj ⁻¹' {x}) :
    (l : P.line ω (o.cycle (ContinuousMap.id X))).1 S' (homologousChains.base _) =
      ((∏ s : T.Simplex 2, P.prismWeight ω S S' s.toSSet ^ ((o.sign s : ℤˣ) : ℤ) : Circle) : ℂ) *
        (l : P.line ω (o.cycle (ContinuousMap.id X))).1 S (homologousChains.base _) := by
  rw [lineBundle_obj_apply _ hω P l S S', coe_homologousChains_base,
    P.toMul_linearCombination_prismCochain_cycle_id ω o S S', transgressionPhase,
    finprod_eq_prod_of_fintype]

/-- The hermitian norm: every element of the line of a bundle has constant modulus. -/
theorem norm_lineBundle_obj_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω y₀).obj P) (S S' : ∀ x, P.proj ⁻¹' {x})
    (y y' : homologousChains y₀) :
    ‖(l : P.line ω y₀).1 S' y'‖ = ‖(l : P.line ω y₀).1 S y‖ := by
  obtain ⟨a, ha⟩ := exists_eq_add_singularChainBoundary y y'
  rw [lineBundle_obj_apply_add_boundary y₀ hω P l S' y y' a ha,
    lineBundle_obj_apply y₀ hω P l S S', norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe,
    one_mul, one_mul]

/-- The hermitian inner product of the line of a bundle is `⟨l, l'⟩ = conj (l S y) * l' S y`,
for every choice `S` of a point in every fibre and every cycle `y`: it is conjugate-linear in
the first variable and does not depend on the choices. -/
theorem inner_lineBundle_obj (hω : groupCohomology.IsMulCocycle₃B ω)
    (P : PrincipalBundleB Γ X) (l l' : (cycleLineBundle ω hω y₀).obj P) (S : ∀ x, P.proj ⁻¹' {x})
    (y : homologousChains y₀) :
    inner ℂ l l' = (starRingEnd ℂ) ((l : P.line ω y₀).1 S y) * (l' : P.line ω y₀).1 S y :=
  P.inner_lineSpace ω y₀ l l' S y

/-- The hermitian norm of an element of the line of a bundle is its constant modulus. -/
theorem norm_lineBundle_obj (hω : groupCohomology.IsMulCocycle₃B ω)
    (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω y₀).obj P) (S : ∀ x, P.proj ⁻¹' {x})
    (y : homologousChains y₀) : ‖l‖ = ‖(l : P.line ω y₀).1 S y‖ :=
  P.norm_lineSpace ω y₀ l S y

/-- An element of the line of a bundle that vanishes at one choice of points and one cycle is
zero: the elements of the line are determined by a single value. -/
theorem lineBundle_obj_eq_zero_of_apply_eq_zero (hω : groupCohomology.IsMulCocycle₃B ω)
    (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω y₀).obj P)
    (S : ∀ x, P.proj ⁻¹' {x}) (y : homologousChains y₀) (h : (l : P.line ω y₀).1 S y = 0) :
    l = 0 :=
  norm_eq_zero.1 ((norm_lineBundle_obj y₀ hω P l S y).trans ((congrArg norm h).trans norm_zero))

/-- For every space, every base chain and every bundle, the space attached to the bundle is a
line or the zero space: its dimension is at most one. -/
theorem finrank_lineBundle_obj_le_one (hω : groupCohomology.IsMulCocycle₃B ω)
    (P : PrincipalBundleB Γ X) : Module.finrank ℂ ((cycleLineBundle ω hω y₀).obj P) ≤ 1 := by
  obtain ⟨S⟩ := P.nonempty_points
  let ev : P.line ω y₀ →ₗ[ℂ] ℂ :=
    { toFun := fun l => l.1 S (homologousChains.base y₀)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev :=
    (injective_iff_map_eq_zero ev).2 fun l hl =>
      lineBundle_obj_eq_zero_of_apply_eq_zero y₀ hω P l S _ hl
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (Module.finrank_self ℂ).le

/-- A morphism of bundles acts on the lines by transport of structure: the image of `l` takes
at the image of a choice of points the value of `l` at that choice. -/
theorem lineBundle_map_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) (l : (cycleLineBundle ω hω y₀).obj P)
    (S : ∀ x, P.proj ⁻¹' {x}) (y : homologousChains y₀) :
    ((cycleLineBundle ω hω y₀).map f l : Q.line ω y₀).1 (f.mapPoints S) y =
      (l : P.line ω y₀).1 S y := by
  exact congrArg (fun S' => (l : P.line ω y₀).1 S' y)
    (funext fun x => Subtype.ext (inv_toFun_toFun f (S x)))

/-- A morphism of bundles acts on the lines by unitary maps: it preserves the inner product. -/
theorem inner_lineBundle_map (hω : groupCohomology.IsMulCocycle₃B ω)
    {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) (l l' : (cycleLineBundle ω hω y₀).obj P) :
    inner ℂ ((cycleLineBundle ω hω y₀).map f l) ((cycleLineBundle ω hω y₀).map f l') = inner ℂ l l' := by
  obtain ⟨S⟩ := P.nonempty_points
  rw [inner_lineBundle_obj y₀ hω Q _ _ (f.mapPoints S) (homologousChains.base y₀),
    lineBundle_map_apply, lineBundle_map_apply,
    inner_lineBundle_obj y₀ hω P l l' S (homologousChains.base y₀)]

/-- Forgetting the inner product gives the functor `P ↦ L_P` to the complex vector spaces. -/
theorem lineBundle_comp_forget₂ (hω : groupCohomology.IsMulCocycle₃B ω) :
    cycleLineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ) = lineFunctor (X := X) ω y₀ :=
  rfl

/-- The sections of the line bundle are the families of elements of the lines that every
morphism of bundles carries into each other. -/
theorem mem_sectionsSubmodule_lineBundle_iff (hω : groupCohomology.IsMulCocycle₃B ω)
    (s : ∀ P : PrincipalBundleB Γ X, (cycleLineBundle ω hω y₀).obj P) :
    s ∈ ModuleCat.sectionsSubmodule (cycleLineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) ↔
      ∀ (P Q : PrincipalBundleB Γ X) (f : P ⟶ Q), (cycleLineBundle ω hω y₀).map f (s P) = s Q :=
  ⟨fun h _ _ f => h f, fun h _ _ f => h _ _ f⟩

/-- The choice of the base cycle in its class is harmless: for a chain `y₁` homologous to `y₀`
the line bundles for the base cycles `y₀` and `y₁` are naturally and unitarily isomorphic, an
element of a line for `y₀` being the same function as its image. -/
theorem exists_lineBundle_iso_of_mem_homologousChains (hω : groupCohomology.IsMulCocycle₃B ω)
    {y₁ : singularChain X 2} [Fact (singularChainBoundary X 2 y₁ = 0)]
    (h : y₁ ∈ homologousChains y₀) :
    ∃ η : cycleLineBundle ω hω y₀ ≅ cycleLineBundle ω hω y₁,
      ∀ (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω y₀).obj P) (S : ∀ x, P.proj ⁻¹' {x})
        (y : singularChain X 2) (hy : y ∈ homologousChains y₁) (hy' : y ∈ homologousChains y₀),
        (η.hom.app P l : P.line ω y₁).1 S ⟨y, hy⟩ = (l : P.line ω y₀).1 S ⟨y, hy'⟩ :=
  ⟨lineBundleRebaseIso hω h, fun P l S y hy _ =>
    lineBundleRebaseIso_hom_app_apply hω h P l S ⟨y, hy⟩⟩

/-- An automorphism `f` of a bundle acts on its line by a phase: the value on the base cycle of
the prism cochain between a choice of points and its image under the inverse of `f`. -/
theorem lineBundle_map_aut (hω : groupCohomology.IsMulCocycle₃B ω)
    {P : PrincipalBundleB Γ X} (f : P ⟶ P) (S₀ : ∀ x, P.proj ⁻¹' {x})
    (l : (cycleLineBundle ω hω y₀).obj P) :
    (cycleLineBundle ω hω y₀).map f l =
      ((Additive.toMul (Finsupp.linearCombination ℤ
        (P.prismCochain ω S₀ ((inv f).mapPoints S₀)) y₀) : Circle) : ℂ) • l := by
  refine sub_eq_zero.1 (P.line_eq_zero_of_apply_eq_zero y₀ ω S₀ _ ?_)
  exact sub_eq_zero.2
    ((l : P.line ω y₀).2.2 S₀ ((inv f).mapPoints S₀) (homologousChains.base y₀))

/-- A section vanishes at every bundle with an automorphism that acts on its line by a phase
other than `1`: the classes of such bundles carry no sections. -/
theorem sections_lineBundle_apply_eq_zero (hω : groupCohomology.IsMulCocycle₃B ω)
    (s : ∀ P : PrincipalBundleB Γ X, (cycleLineBundle ω hω y₀).obj P)
    (hs : s ∈ ModuleCat.sectionsSubmodule
      (cycleLineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    {P : PrincipalBundleB Γ X} (f : P ⟶ P) (S₀ : ∀ x, P.proj ⁻¹' {x})
    (hf : Additive.toMul (Finsupp.linearCombination ℤ
      (P.prismCochain ω S₀ ((inv f).mapPoints S₀)) y₀) ≠ 1) : s P = 0 := by
  have h1 : (cycleLineBundle ω hω y₀).map f (s P) = s P := hs f
  rw [lineBundle_map_aut y₀ hω f S₀ (s P)] at h1
  have h2 : (((Additive.toMul (Finsupp.linearCombination ℤ
      (P.prismCochain ω S₀ ((inv f).mapPoints S₀)) y₀) : Circle) : ℂ) - 1) • s P = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact absurd (Circle.ext ((sub_eq_zero.1 h3).trans Circle.coe_one.symm)) hf
  · exact h3

/-- If every automorphism of a bundle `P` acts as the identity on its line, every element of
that line is the value at `P` of a section of the line bundle: the isomorphism class of such a
bundle carries a line of sections. -/
theorem exists_section_lineBundle_apply_eq (hω : groupCohomology.IsMulCocycle₃B ω)
    (P : PrincipalBundleB Γ X)
    (hP : ∀ (f : P ⟶ P) (l : (cycleLineBundle ω hω y₀).obj P), (cycleLineBundle ω hω y₀).map f l = l)
    (l₀ : (cycleLineBundle ω hω y₀).obj P) :
    ∃ s : ∀ Q : PrincipalBundleB Γ X, (cycleLineBundle ω hω y₀).obj Q,
      s ∈ ModuleCat.sectionsSubmodule
        (cycleLineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) ∧ s P = l₀ := by
  classical
  have key : ∀ {Q : PrincipalBundleB Γ X} (g g' : P ⟶ Q),
      (cycleLineBundle ω hω y₀).map g l₀ = (cycleLineBundle ω hω y₀).map g' l₀ := by
    intro Q g g'
    have h1 : g = (g ≫ inv g') ≫ g' := by simp
    rw [h1, Functor.map_comp]
    exact congrArg ((cycleLineBundle ω hω y₀).map g') (hP (g ≫ inv g') l₀)
  refine ⟨fun Q => if h : Nonempty (P ⟶ Q) then (cycleLineBundle ω hω y₀).map h.some l₀ else 0,
    ?_, ?_⟩
  · rw [mem_sectionsSubmodule_lineBundle_iff]
    intro Q Q' f
    by_cases h : Nonempty (P ⟶ Q)
    · have h' : Nonempty (P ⟶ Q') := ⟨h.some ≫ f⟩
      simp only [dif_pos h, dif_pos h']
      rw [key h'.some (h.some ≫ f), Functor.map_comp]
      rfl
    · have h' : ¬ Nonempty (P ⟶ Q') := fun ⟨g⟩ => h ⟨g ≫ inv f⟩
      simp only [dif_neg h, dif_neg h']
      exact map_zero _
  · have h : Nonempty (P ⟶ P) := ⟨𝟙 P⟩
    simp only [dif_pos h]
    exact hP _ l₀

end Line

section Surface

/-- When every singular `3`-cycle of the space is a boundary, as on a surface, the space
attached to a bundle is a line: it has dimension one. -/
theorem finrank_lineBundle_obj (hω : groupCohomology.IsMulCocycle₃B ω) {y₀ : singularChain X 2}
    [hy₀ : Fact (singularChainBoundary X 2 y₀ = 0)]
    (h3 : ∀ z : singularChain X 3, singularChainBoundary X 3 z = 0 →
      ∃ c : singularChain X 4, singularChainBoundary X 4 c = z) (P : PrincipalBundleB Γ X) :
    Module.finrank ℂ ((cycleLineBundle ω hω y₀).obj P) = 1 :=
  P.finrank_line hω y₀ hy₀.out h3

/-- On a closed oriented surface, for a fundamental cycle as base cycle, the space attached to
a bundle is a line. -/
theorem finrank_lineBundle_obj_fundamentalCycle {Γ : Type v} [Group Γ]
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    {S : BordismB.ClosedOrientedManifold 2} (y₀ : BordismB.FundamentalCycle S)
    (P : PrincipalBundleB Γ S.carrier) :
    Module.finrank ℂ ((lineBundle ω hω y₀).obj P) = 1 :=
  finrank_lineBundle_obj hω (fun _ hz => S.exists_boundary_eq hz) P

/-- On a triangulated surface, a triangulated space without simplices of dimension above two,
for the cycle of an orientation of the triangulation as base cycle, the space attached to a
bundle is a line. -/
theorem finrank_lineBundle_obj_cycle (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) (hT : ∀ s ∈ T.faces, s.card ≤ 3) (P : PrincipalBundleB Γ X) :
    Module.finrank ℂ ((cycleLineBundle ω hω (o.cycle (ContinuousMap.id X))).obj P) = 1 :=
  finrank_lineBundle_obj hω (T.exists_singularChainBoundary_eq_of_card_le (d := 2) hT) P

/-- On a triangulated closed surface, a space locally homeomorphic to the plane, the space
attached to a bundle is a line. -/
theorem finrank_lineBundle_obj_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (hω : groupCohomology.IsMulCocycle₃B ω) (o : T.Orientation 2) (P : PrincipalBundleB Γ X) :
    Module.finrank ℂ ((cycleLineBundle ω hω (o.cycle (ContinuousMap.id X))).obj P) = 1 :=
  finrank_lineBundle_obj_cycle hω o (fun _ hs => T.card_le_of_chartedSpace hs) P

/-- On a surface, evaluation at a choice of points and the base cycle identifies the line of a
bundle with the complex numbers. -/
theorem bijective_lineBundle_obj_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    {y₀ : singularChain X 2} [hy₀ : Fact (singularChainBoundary X 2 y₀ = 0)]
    (h3 : ∀ z : singularChain X 3, singularChainBoundary X 3 z = 0 →
      ∃ c : singularChain X 4, singularChainBoundary X 4 c = z) (P : PrincipalBundleB Γ X)
    (S : ∀ x, P.proj ⁻¹' {x}) :
    Function.Bijective
      (fun l : (cycleLineBundle ω hω y₀).obj P =>
        (l : P.line ω y₀).1 S (homologousChains.base y₀)) :=
  (P.lineEquiv hω y₀ hy₀.out h3 S).bijective

/-- On a surface the line of a bundle has elements of norm one. -/
theorem exists_norm_lineBundle_obj_eq_one (hω : groupCohomology.IsMulCocycle₃B ω)
    {y₀ : singularChain X 2} [Fact (singularChainBoundary X 2 y₀ = 0)]
    (h3 : ∀ z : singularChain X 3, singularChainBoundary X 3 z = 0 →
      ∃ c : singularChain X 4, singularChainBoundary X 4 c = z) (P : PrincipalBundleB Γ X) :
    ∃ l : (cycleLineBundle ω hω y₀).obj P, ‖l‖ = 1 := by
  obtain ⟨S⟩ := P.nonempty_points
  obtain ⟨l, hl⟩ := (bijective_lineBundle_obj_apply (y₀ := y₀) hω h3 P S).2 1
  exact ⟨l, (norm_lineBundle_obj y₀ hω P l S (homologousChains.base y₀)).trans
    ((congrArg norm hl).trans norm_one)⟩

/-- On the cycle of an oriented triangulation the line bundle is the lattice line bundle: on a
surface, restriction of the elements of the lines to that cycle is a natural unitary isomorphism
onto the line bundle whose lines consist of the functions of the choices of points that change
by the transgression phases of the triangulation. -/
theorem exists_lineBundle_iso_transgressionLineBundle (hω : groupCohomology.IsMulCocycle₃B ω)
    (o : T.Orientation 2) (hT : ∀ s ∈ T.faces, s.card ≤ 3) :
    ∃ η : cycleLineBundle ω hω (o.cycle (ContinuousMap.id X)) ≅ transgressionLineBundle ω hω o,
      ∀ (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω (o.cycle (ContinuousMap.id X))).obj P)
        (S : ∀ x, P.proj ⁻¹' {x}),
        (η.hom.app P l : P.transgressionLine ω o).1 S =
          (l : P.line ω (o.cycle (ContinuousMap.id X))).1 S (homologousChains.base _) :=
  ⟨lineBundleIso hω o (T.exists_singularChainBoundary_eq_of_card_le (d := 2) hT),
    lineBundleIso_hom_app_apply hω o (T.exists_singularChainBoundary_eq_of_card_le (d := 2) hT)⟩

/-- On the cycle of an oriented triangulation an automorphism `f` of a bundle acts on its line
by the transgression phase of the triangulation between a choice of points and its image under
the inverse of `f`. -/
theorem lineBundle_map_aut_cycle (hω : groupCohomology.IsMulCocycle₃B ω) (o : T.Orientation 2)
    {P : PrincipalBundleB Γ X} (f : P ⟶ P) (S₀ : ∀ x, P.proj ⁻¹' {x})
    (l : (cycleLineBundle ω hω (o.cycle (ContinuousMap.id X))).obj P) :
    (cycleLineBundle ω hω (o.cycle (ContinuousMap.id X))).map f l =
      (P.transgressionPhase ω o S₀ ((inv f).mapPoints S₀) : ℂ) • l := by
  rw [lineBundle_map_aut _ hω f S₀ l, P.toMul_linearCombination_prismCochain_cycle_id ω o]

/-- The empty surface: the line of a bundle over the empty space, whose one cycle is the zero
chain, has dimension one. -/
theorem finrank_lineBundle_obj_ofIsEmpty [IsEmpty X] (hω : groupCohomology.IsMulCocycle₃B ω)
    (y₀ : singularChain X 2) [Fact (singularChainBoundary X 2 y₀ = 0)]
    (P : PrincipalBundleB Γ X) : Module.finrank ℂ ((cycleLineBundle ω hω y₀).obj P) = 1 :=
  finrank_lineBundle_obj hω
    ((TriangulationB.ofIsEmpty X).exists_singularChainBoundary_eq_of_card_le (d := 2)
      fun s hs => absurd hs (Set.notMem_empty s)) P

/-- On a closed oriented surface, for a fundamental cycle as base cycle, the cycles at which the
elements of the lines take values are the fundamental cycles of the surface, the cycles that
represent its fundamental class: every chain homologous to the base cycle is a fundamental
cycle, every fundamental cycle is homologous to the base cycle, and the values of an element at
two fundamental cycles `y`, `y'` differ by the cochain of the bundle on a chain `a` with
`∂a = y' - y`. -/
theorem lineBundle_obj_apply_fundamentalCycle {Γ : Type v} [Group Γ]
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    {S : BordismB.ClosedOrientedManifold 2} (y₀ : BordismB.FundamentalCycle S)
    (P : PrincipalBundleB Γ S.carrier) (l : (lineBundle ω hω y₀).obj P)
    (Sec : ∀ x, P.proj ⁻¹' {x}) :
    (∀ y : homologousChains y₀.chain,
        Manifold.IsFundamentalCycle S.orientation (y : singularChain S.carrier 2)) ∧
      ∀ y y' : BordismB.FundamentalCycle S,
        ∃ (h : y.chain ∈ homologousChains y₀.chain) (h' : y'.chain ∈ homologousChains y₀.chain)
          (a : singularChain S.carrier 3),
          singularChainBoundary S.carrier 3 a = y'.chain - y.chain ∧
            (l : P.line ω y₀.chain).1 Sec ⟨y'.chain, h'⟩ =
              ((Additive.toMul (Finsupp.linearCombination ℤ (P.charCochain Sec ω) a) : Circle) :
                ℂ) * (l : P.line ω y₀.chain).1 Sec ⟨y.chain, h⟩ := by
  have hset := homologousChains_eq_setOf_isFundamentalCycle S y₀.isFundamentalCycle
  refine ⟨fun y => hset.subset y.2, fun y y' => ?_⟩
  obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub y.isFundamentalCycle y'.isFundamentalCycle
  exact ⟨hset.superset y.isFundamentalCycle, hset.superset y'.isFundamentalCycle, a, ha,
    lineBundle_obj_apply_add_boundary y₀.chain hω P l Sec ⟨y.chain, _⟩ ⟨y'.chain, _⟩ a
      (by rw [ha]; exact (add_sub_cancel _ _).symm)⟩

/-- The choice of the fundamental cycle is harmless: on a closed oriented surface the line
bundles for two fundamental cycles as base cycles are naturally and unitarily isomorphic, an
element of a line for the first being the same function of the fundamental cycles as its
image. -/
theorem exists_lineBundle_iso_fundamentalCycle {Γ : Type v} [Group Γ]
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    {S : BordismB.ClosedOrientedManifold 2} (y₀ y₁ : BordismB.FundamentalCycle S) :
    ∃ η : lineBundle ω hω y₀ ≅ lineBundle ω hω y₁,
      ∀ (P : PrincipalBundleB Γ S.carrier) (l : (lineBundle ω hω y₀).obj P)
        (Sec : ∀ x, P.proj ⁻¹' {x}) (y : singularChain S.carrier 2)
        (hy : y ∈ homologousChains y₁.chain) (hy' : y ∈ homologousChains y₀.chain),
        (η.hom.app P l : P.line ω y₁.chain).1 Sec ⟨y, hy⟩ =
          (l : P.line ω y₀.chain).1 Sec ⟨y, hy'⟩ :=
  exists_lineBundle_iso_of_mem_homologousChains y₀.chain hω
    (S.exists_boundary_eq_sub y₀.isFundamentalCycle y₁.isFundamentalCycle)

/-- The lattice line bundle of a triangulated closed oriented surface: when the cycle
`∑ sign Δ • Δ` of an oriented triangulation is a fundamental cycle of the surface, the line
bundle for any fundamental cycle as base cycle is naturally and unitarily isomorphic to the
line bundle of the transgression phases of the triangulation, by restriction of the elements
of the lines to the cycle of the triangulation. -/
theorem exists_lineBundle_iso_transgressionLineBundle_fundamentalCycle {Γ : Type v}
    [Group Γ] {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    {S : BordismB.ClosedOrientedManifold 2} (y₀ : BordismB.FundamentalCycle S)
    {T : TriangulationB S.carrier} (o : T.Orientation 2)
    (ho : Manifold.IsFundamentalCycle S.orientation (o.cycle (ContinuousMap.id S.carrier))) :
    ∃ (h : o.cycle (ContinuousMap.id S.carrier) ∈ homologousChains y₀.chain)
      (η : lineBundle ω hω y₀ ≅ transgressionLineBundle ω hω o),
      ∀ (P : PrincipalBundleB Γ S.carrier) (l : (lineBundle ω hω y₀).obj P)
        (Sec : ∀ x, P.proj ⁻¹' {x}),
        (η.hom.app P l : P.transgressionLine ω o).1 Sec =
          (l : P.line ω y₀.chain).1 Sec ⟨o.cycle (ContinuousMap.id S.carrier), h⟩ :=
  ⟨S.exists_boundary_eq_sub y₀.isFundamentalCycle ho,
    lineBundleRebaseIso hω (S.exists_boundary_eq_sub y₀.isFundamentalCycle ho) ≪≫
      lineBundleIso hω o (fun _ hz => S.exists_boundary_eq hz),
    fun _ _ _ => rfl⟩

/-- The choice of the oriented triangulation is harmless: for two oriented triangulations of a
space with the same fundamental class, the line bundles for their cycles as base cycles are
naturally and unitarily isomorphic, an element of a line for the first being the same function
as its image. -/
theorem exists_lineBundle_iso_of_fundamentalClass_eq (hω : groupCohomology.IsMulCocycle₃B ω)
    {T' : TriangulationB X} (o : T.Orientation 2) (o' : T'.Orientation 2)
    (h : T.fundamentalClass o = T'.fundamentalClass o') :
    ∃ η : cycleLineBundle ω hω (o.cycle (ContinuousMap.id X)) ≅
        cycleLineBundle ω hω (o'.cycle (ContinuousMap.id X)),
      ∀ (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω (o.cycle (ContinuousMap.id X))).obj P)
        (S : ∀ x, P.proj ⁻¹' {x}) (y : singularChain X 2)
        (hy : y ∈ homologousChains (o'.cycle (ContinuousMap.id X)))
        (hy' : y ∈ homologousChains (o.cycle (ContinuousMap.id X))),
        (η.hom.app P l : P.line ω (o'.cycle (ContinuousMap.id X))).1 S ⟨y, hy⟩ =
          (l : P.line ω (o.cycle (ContinuousMap.id X))).1 S ⟨y, hy'⟩ :=
  exists_lineBundle_iso_of_mem_homologousChains _ hω
    ((homologousChains_cycle_eq_of_fundamentalClass_eq o o' h).symm ▸
      (homologousChains.base (o'.cycle (ContinuousMap.id X))).2)

end Surface

section Untwisted

variable (y₀ : singularChain X 2) [Fact (singularChainBoundary X 2 y₀ = 0)]

/-- For the trivial cocycle the cochain of a bundle and its prism cochains vanish: all the
phases are `1`. -/
theorem toMul_linearCombination_one (P : PrincipalBundleB Γ X) (S S' : ∀ x, P.proj ⁻¹' {x})
    (a : singularChain X 3) (y : singularChain X 2) :
    Additive.toMul (Finsupp.linearCombination ℤ (P.charCochain S (1 : Γ → Γ → Γ → Circle)) a) =
        1 ∧
      Additive.toMul (Finsupp.linearCombination ℤ
        (P.prismCochain (1 : Γ → Γ → Γ → Circle) S S') y) = 1 := by
  have h1 : P.charCochain S (1 : Γ → Γ → Γ → Circle) = 0 := rfl
  have h2 : P.prismCochain (1 : Γ → Γ → Γ → Circle) S S' = 0 := by
    funext σ
    unfold prismCochain prismWeight
    simp only [Pi.one_apply, inv_one, mul_one, ofMul_one, Pi.zero_apply]
  rw [h1, h2, Finsupp.linearCombination_zero_apply, Finsupp.linearCombination_zero_apply]
  exact ⟨rfl, rfl⟩

/-- For the trivial cocycle the line of a bundle consists of the constant functions. -/
theorem lineBundle_one_obj_apply (P : PrincipalBundleB Γ X)
    (l : (cycleLineBundle (1 : Γ → Γ → Γ → Circle) groupCohomology.isMulCocycle₃_one y₀).obj P)
    (S S' : ∀ x, P.proj ⁻¹' {x}) (y y' : homologousChains y₀) :
    (l : P.line 1 y₀).1 S' y' = (l : P.line 1 y₀).1 S y := by
  obtain ⟨a, ha⟩ := exists_eq_add_singularChainBoundary y y'
  rw [lineBundle_obj_apply_add_boundary y₀ _ P l S' y y' a ha,
    lineBundle_obj_apply y₀ _ P l S S', (toMul_linearCombination_one P S' S' a y).1,
    (toMul_linearCombination_one P S S' a y).2, Circle.coe_one, one_mul, one_mul]

/-- For the trivial cocycle every constant function is in the line of a bundle. -/
theorem exists_lineBundle_one_obj_apply_eq (P : PrincipalBundleB Γ X) (z : ℂ) :
    ∃ l : (cycleLineBundle (1 : Γ → Γ → Γ → Circle) groupCohomology.isMulCocycle₃_one y₀).obj P,
      ∀ S y, (l : P.line 1 y₀).1 S y = z :=
  ⟨⟨fun _ _ => z, fun S y _ a _ => by
      rw [(toMul_linearCombination_one P S S a y).1, Circle.coe_one, one_mul],
    fun S S' y => by
      rw [(toMul_linearCombination_one P S S' 0 y).2, Circle.coe_one, one_mul]⟩,
    fun _ _ => rfl⟩

/-- For the trivial cocycle every automorphism of a bundle acts on its line as the identity. -/
theorem lineBundle_one_map_aut {P : PrincipalBundleB Γ X} (f : P ⟶ P)
    (l : (cycleLineBundle (1 : Γ → Γ → Γ → Circle) groupCohomology.isMulCocycle₃_one y₀).obj P) :
    (cycleLineBundle (1 : Γ → Γ → Γ → Circle) groupCohomology.isMulCocycle₃_one y₀).map f l = l := by
  apply Subtype.ext
  funext S y
  exact lineBundle_one_obj_apply y₀ P l S ((inv f).mapPoints S) y y

/-- For the trivial cocycle a section takes the same value at all points of isomorphic
bundles: the sections are the functions on the isomorphism classes of bundles. -/
theorem sections_lineBundle_one_apply
    (s : ∀ R : PrincipalBundleB Γ X,
      (cycleLineBundle (1 : Γ → Γ → Γ → Circle) groupCohomology.isMulCocycle₃_one y₀).obj R)
    (hs : s ∈ ModuleCat.sectionsSubmodule
      (cycleLineBundle (1 : Γ → Γ → Γ → Circle) groupCohomology.isMulCocycle₃_one y₀ ⋙
        forget₂ HermitianSpace (ModuleCat ℂ)))
    {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) (S : ∀ x, P.proj ⁻¹' {x})
    (S' : ∀ x, Q.proj ⁻¹' {x}) (y y' : homologousChains y₀) :
    (s Q : Q.line 1 y₀).1 S' y' = (s P : P.line 1 y₀).1 S y := by
  have h1 := lineBundle_map_apply y₀ groupCohomology.isMulCocycle₃_one f (s P) S y
  have h2 : (cycleLineBundle (1 : Γ → Γ → Γ → Circle) groupCohomology.isMulCocycle₃_one y₀).map f
      (s P) = s Q := hs f
  rw [h2] at h1
  rw [← h1]
  exact lineBundle_one_obj_apply y₀ Q _ _ _ _ _

end Untwisted

section Conjugate

variable (y₀ : singularChain X 2) [Fact (singularChainBoundary X 2 y₀ = 0)]

/-- Inverting the cocycle inverts the phases of the cochain of a bundle and of its prism
cochains. -/
theorem toMul_linearCombination_inv (ω : Γ → Γ → Γ → Circle) (P : PrincipalBundleB Γ X)
    (S S' : ∀ x, P.proj ⁻¹' {x}) (a : singularChain X 3) (y : singularChain X 2) :
    Additive.toMul (Finsupp.linearCombination ℤ (P.charCochain S ω⁻¹) a) =
        (Additive.toMul (Finsupp.linearCombination ℤ (P.charCochain S ω) a))⁻¹ ∧
      Additive.toMul (Finsupp.linearCombination ℤ (P.prismCochain ω⁻¹ S S') y) =
        (Additive.toMul (Finsupp.linearCombination ℤ (P.prismCochain ω S S') y))⁻¹ := by
  have h1 : P.charCochain S ω⁻¹ = -P.charCochain S ω := rfl
  have h2 : P.prismCochain ω⁻¹ S S' = -P.prismCochain ω S S' := by
    funext σ
    unfold prismCochain prismWeight
    simp only [Pi.inv_apply, Pi.neg_apply, ← ofMul_inv]
    rw [mul_inv, mul_inv]
  have h : ∀ {α : Type u} (φ : α → Additive Circle) (z : α →₀ ℤ),
      Finsupp.linearCombination ℤ (-φ) z = -Finsupp.linearCombination ℤ φ z := fun φ z => by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.neg_apply, smul_neg,
      Finset.sum_neg_distrib]
  rw [h1, h2, h, h]
  exact ⟨rfl, rfl⟩

/-- Inverting the cocycle gives the complex conjugate line: the conjugate of an element of the
line of a bundle is an element of its line for the inverse cocycle. -/
theorem exists_lineBundle_inv_obj_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω y₀).obj P) :
    ∃ l' : (cycleLineBundle ω⁻¹ hω.inv y₀).obj P,
      ∀ S y, (l' : P.line ω⁻¹ y₀).1 S y = (starRingEnd ℂ) ((l : P.line ω y₀).1 S y) :=
  ⟨⟨fun S y => (starRingEnd ℂ) ((l : P.line ω y₀).1 S y), fun S y y' a h => by
      change (starRingEnd ℂ) ((l : P.line ω y₀).1 S y') =
        _ * (starRingEnd ℂ) ((l : P.line ω y₀).1 S y)
      rw [lineBundle_obj_apply_add_boundary y₀ hω P l S y y' a h, map_mul,
        (toMul_linearCombination_inv ω P S S a y).1, Circle.coe_inv_eq_conj],
    fun S S' y => by
      change (starRingEnd ℂ) ((l : P.line ω y₀).1 S' y) =
        _ * (starRingEnd ℂ) ((l : P.line ω y₀).1 S y)
      rw [lineBundle_obj_apply y₀ hω P l S S' y, map_mul,
        (toMul_linearCombination_inv ω P S S' 0 y).2, Circle.coe_inv_eq_conj]⟩,
    fun _ _ => rfl⟩

omit [Fact (singularChainBoundary X 2 y₀ = 0)] in
variable {y₀} in
/-- The chains homologous to the negative of the base cycle are the negatives of the chains
homologous to the base cycle. -/
theorem neg_mem_homologousChains {y : singularChain X 2} (hy : y ∈ homologousChains (-y₀)) :
    -y ∈ homologousChains y₀ := by
  obtain ⟨a, ha⟩ := hy
  refine ⟨-a, ?_⟩
  rw [map_neg, ha]
  abel

/-- Reversing the orientation of the surface gives the complex conjugate line: the conjugate of
an element of the line of a bundle, taken at the negatives of the cycles, is an element of its
line for the negative of the base cycle, which represents the fundamental class of the surface
with the opposite orientation. -/
theorem exists_lineBundle_neg_obj_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω y₀).obj P) :
    ∃ l' : (cycleLineBundle ω hω (-y₀)).obj P,
      ∀ S (y : homologousChains (-y₀)),
        (l' : P.line ω (-y₀)).1 S y =
          (starRingEnd ℂ) ((l : P.line ω y₀).1 S ⟨-y, neg_mem_homologousChains y.2⟩) := by
  refine ⟨⟨fun S y => (starRingEnd ℂ)
    ((l : P.line ω y₀).1 S ⟨-y, neg_mem_homologousChains y.2⟩), ?_, ?_⟩, fun _ _ => rfl⟩
  · intro S y y' a h
    change (starRingEnd ℂ) ((l : P.line ω y₀).1 S ⟨-y', neg_mem_homologousChains y'.2⟩) =
      _ * (starRingEnd ℂ) ((l : P.line ω y₀).1 S ⟨-y, neg_mem_homologousChains y.2⟩)
    rw [lineBundle_obj_apply_add_boundary y₀ hω P l S ⟨-y, neg_mem_homologousChains y.2⟩
      ⟨-y', neg_mem_homologousChains y'.2⟩ (-a)
      (by
        change -(y' : singularChain X 2) = -(y : singularChain X 2) + _
        rw [h, map_neg, neg_add]), map_mul,
      map_neg, toMul_neg, Circle.coe_inv_eq_conj, Complex.conj_conj]
  · intro S S' y
    change (starRingEnd ℂ) ((l : P.line ω y₀).1 S' ⟨-y, neg_mem_homologousChains y.2⟩) =
      _ * (starRingEnd ℂ) ((l : P.line ω y₀).1 S ⟨-y, neg_mem_homologousChains y.2⟩)
    rw [lineBundle_obj_apply y₀ hω P l S S' ⟨-y, neg_mem_homologousChains y.2⟩, map_mul,
      map_neg, toMul_neg, Circle.coe_inv_eq_conj, Complex.conj_conj]

end Conjugate

section Additivity

/-- Additivity.  Let a fundamental cycle `y` of a closed oriented surface be the sum of the
images of the base cycles `y₁`, `y₂` of two parts carried into it, as for a disjoint union.
Then the product of an element of the line of the restriction of a bundle to one part and an
element of the line of its restriction to the other is an element of the line of the bundle:
some element of the line of the bundle has, at every choice of points and the cycle `y`, the
product of the values at the induced choices and the base cycles of the parts. -/
theorem exists_lineBundle_obj_apply_eq_mul {Γ : Type v} [Group Γ] {ω : Γ → Γ → Γ → Circle}
    {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (hω : groupCohomology.IsMulCocycle₃B ω) {S : BordismB.ClosedOrientedManifold 2}
    (y : BordismB.FundamentalCycle S) (ι₁ : C(Y₁, S.carrier)) (ι₂ : C(Y₂, S.carrier))
    (y₁ : singularChain Y₁ 2) [Fact (singularChainBoundary Y₁ 2 y₁ = 0)]
    (y₂ : singularChain Y₂ 2) [Fact (singularChainBoundary Y₂ 2 y₂ = 0)]
    (hc : y.chain = singularChainPush 2 ι₁ y₁ + singularChainPush 2 ι₂ y₂)
    (P : PrincipalBundleB Γ S.carrier) (l₁ : (cycleLineBundle ω hω y₁).obj (P.pullback ι₁))
    (l₂ : (cycleLineBundle ω hω y₂).obj (P.pullback ι₂)) :
    ∃ l : (lineBundle ω hω y).obj P, ∀ Sec : ∀ x, P.proj ⁻¹' {x},
      (l : P.line ω y.chain).1 Sec (homologousChains.base y.chain) =
        (l₁ : (P.pullback ι₁).line ω y₁).1 (P.pullbackPoints ι₁ Sec) (homologousChains.base y₁) *
          (l₂ : (P.pullback ι₂).line ω y₂).1 (P.pullbackPoints ι₂ Sec)
            (homologousChains.base y₂) := by
  obtain ⟨μ, hμ⟩ := P.exists_line_tensor hω y.isFundamentalCycle.boundary_eq_zero
    (fun _ hz => S.exists_boundary_eq hz) ι₁ ι₂ y₁ y₂ hc
  exact ⟨μ l₁ l₂, hμ l₁ l₂⟩

/-- The product of the lines is multiplicative for the norms: an element of the line of a
bundle whose value is the product of the values of elements of the lines over two parts has
the product of their norms as its norm. -/
theorem norm_lineBundle_obj_of_apply_eq_mul {Y₁ Y₂ : Type u} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] (hω : groupCohomology.IsMulCocycle₃B ω) (y : singularChain X 2)
    [Fact (singularChainBoundary X 2 y = 0)] (ι₁ : C(Y₁, X)) (ι₂ : C(Y₂, X))
    (y₁ : singularChain Y₁ 2) [Fact (singularChainBoundary Y₁ 2 y₁ = 0)]
    (y₂ : singularChain Y₂ 2) [Fact (singularChainBoundary Y₂ 2 y₂ = 0)]
    (P : PrincipalBundleB Γ X) (l : (cycleLineBundle ω hω y).obj P)
    (l₁ : (cycleLineBundle ω hω y₁).obj (P.pullback ι₁))
    (l₂ : (cycleLineBundle ω hω y₂).obj (P.pullback ι₂)) (S : ∀ x, P.proj ⁻¹' {x})
    (h : (l : P.line ω y).1 S (homologousChains.base y) =
      (l₁ : (P.pullback ι₁).line ω y₁).1 (P.pullbackPoints ι₁ S) (homologousChains.base y₁) *
        (l₂ : (P.pullback ι₂).line ω y₂).1 (P.pullbackPoints ι₂ S)
          (homologousChains.base y₂)) :
    ‖l‖ = ‖l₁‖ * ‖l₂‖ := by
  rw [norm_lineBundle_obj y hω P l S (homologousChains.base y),
    norm_lineBundle_obj y₁ hω (P.pullback ι₁) l₁ (P.pullbackPoints ι₁ S)
      (homologousChains.base y₁),
    norm_lineBundle_obj y₂ hω (P.pullback ι₂) l₂ (P.pullbackPoints ι₂ S)
      (homologousChains.base y₂), ← norm_mul]
  exact congrArg norm h

end Additivity

section Values

open TriangulationB.simplexBoundaryB

/-- Every space carries a principal bundle with a continuous choice of a point in every fibre:
the product with the group, with the unit section. -/
theorem exists_continuous_choice (Γ : Type v) [Group Γ] (X : Type u) [TopologicalSpace X] :
    ∃ (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}),
      Continuous fun x => (S x : P.TotalSpace) := by
  let _ : TopologicalSpace Γ := ⊥
  exact ⟨@PrincipalBundleB.mk Γ _ X _ (X × Γ) inferInstance
    (IsQuotientCoveringMap.prodRightMulAction X Γ) Prod.fst
    (IsQuotientCoveringMap.fst_prodRightMulAction X Γ), fun x => ⟨((x, 1) : X × Γ), rfl⟩,
    continuous_id.prodMk continuous_const⟩

/-- A value of the line bundle on the `2`-sphere.  For the group of order two and its
non-trivial normalised `3`-cocycle, with the value `-1` when all three arguments are the
generator and `1` otherwise, some bundle over the boundary of the `3`-simplex has two choices
`S`, `S'` of a point in every fibre between which every element of its line, for the cycle of
the triangulation as base cycle, changes sign on that cycle. -/
theorem exists_lineBundle_zmodTwo_obj_apply_eq_neg :
    ∃ (P : PrincipalBundleB (Multiplicative (ZMod 2))
        (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization)
      (S S' : ∀ x, P.proj ⁻¹' {x}),
      ∀ l : (cycleLineBundle
          (fun a b c : Multiplicative (ZMod 2) =>
            if a = 1 ∨ b = 1 ∨ c = 1 then (1 : Circle) else -1)
          isMulCocycle₃_zmodTwo ((orientation 2).cycle (ContinuousMap.id _))).obj P,
        (l : P.line _ ((orientation 2).cycle (ContinuousMap.id _))).1 S'
            (homologousChains.base _) =
          -(l : P.line _ ((orientation 2).cycle (ContinuousMap.id _))).1 S
            (homologousChains.base _) := by
  obtain ⟨P, S, hS⟩ := exists_continuous_choice (Multiplicative (ZMod 2))
    (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization
  obtain ⟨S', hS'⟩ := (P.exists_transgressionPhase_simplexBoundary_eq_neg_one S hS).1
  refine ⟨P, S, S', fun l => ?_⟩
  rw [lineBundle_obj_apply _ _ P l S S', coe_homologousChains_base,
    P.toMul_linearCombination_prismCochain_cycle_id _ (orientation 2) S S', hS',
    Circle.coe_neg, Circle.coe_one, neg_one_mul]

/-- The `3`-cocycle `ω (a, b, c) = ζ ^ (a * ⌊(b + c) / 3⌋)`, `ζ = exp (2 π i / 3)`, of the
cyclic group of order three, its elements read as the numbers `0`, `1`, `2`. -/
noncomputable def zmodThreeCocycle (a b c : Multiplicative (ZMod 3)) : Circle :=
  Circle.exp (2 * Real.pi / 3 * ((a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / 3) : ℕ) : ℝ))

/-- The cycle of the boundary of the `3`-simplex, a triangulated sphere, for its standard
orientation: the base cycle of the value below. -/
noncomputable abbrev simplexBoundaryCycle :
    singularChain (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization 2 :=
  (orientation 2).cycle (ContinuousMap.id _)

/-- A value that is not real: the direction of the homotopy.  For the `3`-cocycle
`ω (a, b, c) = ζ ^ (a * ⌊(b + c) / 3⌋)`, `ζ = exp (2 π i / 3)`, of the cyclic group of order
three with generator `g`, let `S` be a continuous section of a bundle over the boundary of the
`3`-simplex, and let `S'` differ from `S` by `g` over the vertices `1`, `3` and not at all over
the vertices `0`, `2`.  Then every element of the line, for the cycle `y₀` of the triangulation
as base cycle, has at `S'` and `y₀` its value at `S` and `y₀` multiplied by `ζ`: the phase from
`S` to `S'` is `ζ`, and not its inverse. -/
theorem lineBundle_zmodThreeCocycle_obj_apply
    (P : PrincipalBundleB (Multiplicative (ZMod 3))
      (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization)
    (S S' : ∀ x, P.proj ⁻¹' {x}) (hS : Continuous fun x => (S x : P.TotalSpace))
    (hS' : ∀ i : Fin 4, P.gaugeDiff S S' ((TriangulationB.simplexBoundaryB 2).toHomeomorph
      ((TriangulationB.simplexBoundaryB 2).complex.vertex i)) =
        Multiplicative.ofAdd (((i : ℕ) % 2 : ℕ) : ZMod 3))
    (l : (cycleLineBundle zmodThreeCocycle groupCohomology.isMulCocycle₃_zmodThree
      simplexBoundaryCycle).obj P) :
    (l : P.line _ simplexBoundaryCycle).1 S' (homologousChains.base simplexBoundaryCycle) =
      Circle.exp (2 * Real.pi / 3) *
        (l : P.line _ simplexBoundaryCycle).1 S (homologousChains.base simplexBoundaryCycle) := by
  rw [lineBundle_obj_apply _ _ P l S S', coe_homologousChains_base,
    P.toMul_linearCombination_prismCochain_cycle_id _ (orientation 2) S S']
  exact congrArg (fun c : Circle => (c : ℂ) * _)
    (P.transgressionPhase_simplexBoundary_zmodThree S S' hS hS')

/-- The hypothesis of the preceding value can be met: a choice of a point in every fibre can be
moved by any group elements over the vertices of a triangulation. -/
theorem exists_gaugeDiff_vertex (T : TriangulationB X) (P : PrincipalBundleB Γ X)
    (S : ∀ x, P.proj ⁻¹' {x}) (g : Fin T.numVertices → Γ) :
    ∃ S' : ∀ x, P.proj ⁻¹' {x},
      ∀ i, P.gaugeDiff S S' (T.toHomeomorph (T.complex.vertex i)) = g i := by
  have : Inhabited Γ := ⟨1⟩
  obtain ⟨h, hh⟩ := T.exists_apply_vertex_eq g
  refine ⟨P.movePoints S h, fun i => ?_⟩
  rw [P.gaugeDiff_eq_iff, ← hh]
  rfl

end Values

section ClosedSurface

open BordismB

/-- Example. The closed oriented sphere `S²`: for the group of order two and its non-trivial
normalised `3`-cocycle, some bundle over the sphere has two choices of a point in every fibre
between which every element of its line changes sign on the fundamental cycle of the boundary of
the simplex.  So no element of that line other than zero is a constant function. -/
theorem exists_lineBundle_sphere_apply_eq_neg :
    ∃ (P : PrincipalBundleB (Multiplicative (ZMod 2)) (ClosedOrientedManifold.sphere 2).carrier)
      (S S' : ∀ x, P.proj ⁻¹' {x}),
      ∀ l : (lineBundle
          (fun a b c : Multiplicative (ZMod 2) =>
            if a = 1 ∨ b = 1 ∨ c = 1 then (1 : Circle) else -1)
          isMulCocycle₃_zmodTwo (ClosedOrientedManifold.sphere.fundamentalCycle 2)).obj P,
        (l : P.line _ _).1 S'
            (homologousChains.base (ClosedOrientedManifold.sphere.fundamentalCycle 2).chain) =
          -(l : P.line _ _).1 S
            (homologousChains.base (ClosedOrientedManifold.sphere.fundamentalCycle 2).chain) := by
  obtain ⟨Q, R, hR⟩ := exists_continuous_choice (Multiplicative (ZMod 2))
    (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization
  obtain ⟨P, S, hS⟩ := exists_continuous_choice (Multiplicative (ZMod 2))
    (ClosedOrientedManifold.sphere 2).carrier
  let o := Manifold.sphereTriangulationOrientation 2
  obtain ⟨h, hh⟩ := (Manifold.sphereTriangulation 2).exists_apply_vertex_eq
    (Γ := Multiplicative (ZMod 2)) ![Multiplicative.ofAdd 1, 1, Multiplicative.ofAdd 1, 1]
  let ω : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Circle :=
    fun a b c => if a = 1 ∨ b = 1 ∨ c = 1 then (1 : Circle) else -1
  have hval : P.transgressionPhase ω o S (P.movePoints S h) = -1 := by
    have h0 := Q.transgressionPhase_simplexBoundary_eq_neg_one ω (fun a b c habc => if_pos habc)
      (if_neg (by decide)) R hR (fun x => h (Manifold.simplexBoundaryHomeomorphSphere 2 x))
      (hh (0 : Fin 4)) (hh (1 : Fin 4)) (hh (2 : Fin 4)) (hh (3 : Fin 4))
    rw [Q.transgressionPhase_movePoints_right_of_continuous ω
      (TriangulationB.simplexBoundaryB.orientation 2) R hR] at h0
    rw [P.transgressionPhase_movePoints_right_of_continuous ω o S hS h]
    exact h0
  refine ⟨P, S, P.movePoints S h, fun l => ?_⟩
  have hl := lineBundle_obj_apply _ isMulCocycle₃_zmodTwo P l S (P.movePoints S h)
    (homologousChains.base (ClosedOrientedManifold.sphere.fundamentalCycle 2).chain)
  have hy : Additive.toMul (Finsupp.linearCombination ℤ (P.prismCochain ω S (P.movePoints S h))
      o.singularChain) = -1 := by
    refine Eq.trans ?_ ((P.toMul_linearCombination_prismCochain_cycle_id ω o S
      (P.movePoints S h)).trans hval)
    exact congrArg (fun c => Additive.toMul (Finsupp.linearCombination ℤ
      (P.prismCochain ω S (P.movePoints S h)) c)) o.cycle_id.symm
  exact hl.trans ((congrArg (fun c : Circle => (c : ℂ) * _) hy).trans
    (by rw [Circle.coe_neg, Circle.coe_one, neg_one_mul]))

/-- On a closed oriented surface the line of every bundle is, by a unitary isomorphism that is
natural in the bundle, the line of the nerve in degree `d = 2`, whose elements are functions of
all fundamental cycles. -/
theorem exists_natIso_bundleLineFunctor {Γ : Type v} [Group Γ] {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {Y : ClosedOrientedManifold 2}
    (y : FundamentalCycle Y) :
    ∃ η : ∀ Q : PrincipalBundleB Γ Y.carrier,
        nerveBundleLine (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf Q ≃ₗᵢ[ℂ]
          (lineBundle ω hω y).obj Q,
      ∀ (P Q : PrincipalBundleB Γ Y.carrier) (f : P ⟶ Q) l,
        (lineBundle ω hω y).map f (η P l) = η Q (nerveBundleLine.map f l) :=
  ⟨fun Q => nerveBundleLine.lineBundleEquiv hω y Q, fun _ _ _ _ => rfl⟩

end ClosedSurface

section SurfaceProperties

open BordismB Simplicial
open scoped Manifold

variable {G : Type v} [Group G] {α : G → G → G → Circle}
  (hα : groupCohomology.IsMulCocycle₃B α) {M : ClosedOrientedManifold 2}
  (m : FundamentalCycle M)

/-- Over a surface the line has no holonomy: for every choice of a point in every fibre, every
complex number is the value at that choice and the fundamental cycle of exactly one element, and
the modulus of that value is the norm. -/
theorem existsUnique_lineBundle_obj_apply_surface (Q : PrincipalBundleB G M.carrier)
    (S : ∀ x, Q.proj ⁻¹' {x}) (c : ℂ) :
    (∃! l : (lineBundle α hα m).obj Q,
        (l : Q.line α m.chain).1 S (homologousChains.base m.chain) = c) ∧
      ∀ l l' : (lineBundle α hα m).obj Q,
        ‖l‖ = ‖(l : Q.line α m.chain).1 S (homologousChains.base m.chain)‖ ∧
          inner ℂ l l' = (starRingEnd ℂ) ((l : Q.line α m.chain).1 S
              (homologousChains.base m.chain)) *
            (l' : Q.line α m.chain).1 S (homologousChains.base m.chain) := by
  have hb := bijective_lineBundle_obj_apply (y₀ := m.chain) hα
    (fun _ hz => M.exists_boundary_eq hz) Q S
  exact ⟨hb.existsUnique c, fun l l' =>
    ⟨norm_lineBundle_obj m.chain hα Q l S (homologousChains.base m.chain),
      inner_lineBundle_obj m.chain hα Q l l' S (homologousChains.base m.chain)⟩⟩

/-- Over a surface any two choices of a point in every fibre are joined by the prism weight: the
value of an element at `S'` is the weight on the fundamental cycle times its value at `S`, and
the weights compose, so every element is one invariant section. -/
theorem lineBundle_obj_apply_surface (Q : PrincipalBundleB G M.carrier)
    (l : (lineBundle α hα m).obj Q) (S S' S'' : ∀ x, Q.proj ⁻¹' {x}) :
    (l : Q.line α m.chain).1 S' (homologousChains.base m.chain) =
        ((Additive.toMul (Finsupp.linearCombination ℤ (Q.prismCochain α S S') m.chain) :
          Circle) : ℂ) * (l : Q.line α m.chain).1 S (homologousChains.base m.chain) ∧
      Finsupp.linearCombination ℤ (Q.prismCochain α S S'') m.chain =
        Finsupp.linearCombination ℤ (Q.prismCochain α S S') m.chain +
          Finsupp.linearCombination ℤ (Q.prismCochain α S' S'') m.chain :=
  ⟨lineBundle_obj_apply m.chain hα Q l S S' (homologousChains.base m.chain),
    Q.linearCombination_prismCochain_add hα S S' S'' Fact.out⟩

/-- Bundle morphisms over the surface act on the lines by transport of the choices of points,
isometrically: at the image of a choice under the morphism the image has the old value. -/
theorem lineBundle_map_apply_surface {Q R : PrincipalBundleB G M.carrier} (f : Q ⟶ R)
    (l : (lineBundle α hα m).obj Q) (S : ∀ x, Q.proj ⁻¹' {x})
    (y : homologousChains m.chain) :
    ((lineBundle α hα m).map f l : R.line α m.chain).1 (f.mapPoints S) y =
        (l : Q.line α m.chain).1 S y ∧
      ‖(lineBundle α hα m).map f l‖ = ‖l‖ := by
  have h := lineBundle_map_apply m.chain hα f l S y
  exact ⟨h, (norm_lineBundle_obj m.chain hα R _ (f.mapPoints S) y).trans
    ((congrArg norm h).trans (norm_lineBundle_obj m.chain hα Q l S y).symm)⟩

/-- The sections over a surface: an automorphism that acts on the line of a bundle by a phase
other than `1` kills every section there, and if all automorphisms act trivially every element
of that line is the value of a section, a whole line of them. -/
theorem sections_lineBundle_surface (Q : PrincipalBundleB G M.carrier) :
    ((∃ (f : Q ⟶ Q) (l : (lineBundle α hα m).obj Q), (lineBundle α hα m).map f l ≠ l) →
        ∀ s : ModuleCat.sectionsSubmodule
          (lineBundle α hα m ⋙ forget₂ HermitianSpace (ModuleCat ℂ)), s.1 Q = 0) ∧
      ((∀ (f : Q ⟶ Q) (l : (lineBundle α hα m).obj Q), (lineBundle α hα m).map f l = l) →
        ∀ l₀ : (lineBundle α hα m).obj Q, ∃ s : ModuleCat.sectionsSubmodule
          (lineBundle α hα m ⋙ forget₂ HermitianSpace (ModuleCat ℂ)), s.1 Q = l₀) := by
  refine ⟨?_, fun h l₀ => ?_⟩
  · rintro ⟨f, l, hl⟩ s
    obtain ⟨S⟩ := Q.nonempty_points
    refine sections_lineBundle_apply_eq_zero m.chain hα s.1 s.2 f S fun h1 => hl ?_
    exact (lineBundle_map_aut m.chain hα f S l).trans
      (by rw [h1, Circle.coe_one, one_smul])
  · obtain ⟨s, hs, hs'⟩ := exists_section_lineBundle_apply_eq m.chain hα Q h l₀
    exact ⟨⟨s, hs⟩, hs'⟩

/-- The trivial theory: for the cocycle `1` the elements of the lines over a surface are the
constant functions and every automorphism acts as the identity. -/
theorem lineBundle_one_surface {Q : PrincipalBundleB G M.carrier}
    (l : (lineBundle (1 : G → G → G → Circle) groupCohomology.isMulCocycle₃_one m).obj Q)
    (f : Q ⟶ Q) :
    (lineBundle (1 : G → G → G → Circle) groupCohomology.isMulCocycle₃_one m).map f l = l ∧
      ∀ (S S' : ∀ x, Q.proj ⁻¹' {x}) (y y' : homologousChains m.chain),
        (l : Q.line 1 m.chain).1 S' y' = (l : Q.line 1 m.chain).1 S y :=
  ⟨lineBundle_one_map_aut m.chain f l, fun S S' y y' =>
    lineBundle_one_obj_apply m.chain Q l S S' y y'⟩

/-- The empty surface: its line is `ℂ`.  The value of an element does not depend on the choice
of points or on the cycle, and taking that value is an isometry onto the complex numbers. -/
theorem exists_lineBundle_obj_linearIsometryEquiv_of_isEmpty [IsEmpty M.carrier]
    (Q : PrincipalBundleB G M.carrier) :
    ∃ e : (lineBundle α hα m).obj Q ≃ₗᵢ[ℂ] ℂ, ∀ (l : (lineBundle α hα m).obj Q)
      (S : ∀ x, Q.proj ⁻¹' {x}) (y : homologousChains m.chain),
      e l = (l : Q.line α m.chain).1 S y := by
  obtain ⟨S₀⟩ := Q.nonempty_points
  let e₀ := Q.lineEquiv hα m.chain Fact.out (fun _ hz => M.exists_boundary_eq hz) S₀
  refine ⟨⟨(e₀ : (lineBundle α hα m).obj Q ≃ₗ[ℂ] ℂ), fun l =>
    (norm_lineBundle_obj m.chain hα Q l S₀ (homologousChains.base m.chain)).symm⟩,
    fun l S y => ?_⟩
  have : IsEmpty ((TopCat.toSSet.obj (TopCat.of M.carrier)) _⦋2⦌) :=
    ⟨fun σ => IsEmpty.false (TopCat.toSSetObjEquiv _ _ σ (stdSimplex.vertex 0) : M.carrier)⟩
  change (l : Q.line α m.chain).1 S₀ (homologousChains.base m.chain) = _
  exact congrArg₂ ((l : Q.line α m.chain).1)
    (funext fun x => isEmptyElim x) (Subtype.ext (Subsingleton.elim _ _))

/-- Reversal of the orientation: the negative of the fundamental cycle is a fundamental cycle of
the reversed surface, and taking complex conjugates of values is a conjugate-linear isometry of
the line onto the line over the reversed surface. -/
theorem exists_lineBundle_reverse_isometry (Q : PrincipalBundleB G M.carrier) :
    ∃ m' : FundamentalCycle M.reverse, m'.chain = -m.chain ∧
      ∃ A : (lineBundle α hα m).obj Q ≃ₗᵢ⋆[ℂ] (lineBundle α hα m').obj Q,
        ∀ l S (y : homologousChains m'.chain) (hy : -y.1 ∈ homologousChains (X := M.carrier) m.chain),
          ((A l : Q.line α m'.chain)).1 S y =
            (starRingEnd ℂ) ((l : Q.line α m.chain).1 S ⟨-y.1, hy⟩) := by
  let m' : FundamentalCycle M.reverse := ⟨-m.chain, m.isFundamentalCycle.neg_orientation⟩
  refine ⟨m', rfl, ?_⟩
  have : Fact (singularChainBoundary M.carrier 2 (-m.chain) = 0) :=
    m'.fact_singularChainBoundary_chain
  choose g hg using exists_lineBundle_neg_obj_apply (ω := α) m.chain hα Q
  obtain ⟨S₀⟩ := Q.nonempty_points
  let e₁ := Q.lineEquiv hα (-m.chain) this.out (fun _ hz => M.exists_boundary_eq hz) S₀
  have hadd : ∀ l l', g (l + l') = g l + g l' := fun l l' => Subtype.ext (funext fun S => funext
    fun y => (hg _ S y).trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (hg l S y).symm (hg l' S y).symm)))
  have hsmul : ∀ (c : ℂ) l, g (c • l) = (starRingEnd ℂ) c • g l := fun c l => Subtype.ext
    (funext fun S => funext fun y => (hg _ S y).trans ((map_mul _ _ _).trans
      (congrArg ((starRingEnd ℂ) c * ·) (hg l S y).symm)))
  have hnorm : ∀ l, ‖g l‖ = ‖l‖ := fun l => by
    refine (norm_lineBundle_obj (-m.chain) hα Q (g l) S₀ (homologousChains.base _)).trans ?_
    refine (congrArg norm (hg l S₀ _)).trans ((RCLike.norm_conj _).trans ?_)
    exact (norm_lineBundle_obj m.chain hα Q l S₀ _).symm
  let A₀ : (lineBundle α hα m).obj Q →ₗᵢ⋆[ℂ] (lineBundle α hα m').obj Q :=
    ⟨⟨⟨g, hadd⟩, hsmul⟩, hnorm⟩
  refine ⟨LinearIsometryEquiv.ofSurjective A₀ fun k => ?_, fun l S y hy => hg l S y⟩
  have h0 : -(-m.chain) ∈ homologousChains m.chain :=
    neg_mem_homologousChains (homologousChains.base (-m.chain)).2
  obtain ⟨l, hl⟩ := (bijective_lineBundle_obj_apply (y₀ := m.chain) hα
    (fun _ hz => M.exists_boundary_eq hz) Q S₀).2 ((starRingEnd ℂ) (e₁ k))
  refine ⟨l, e₁.injective ((hg l S₀ (homologousChains.base _)).trans ?_)⟩
  rw [show (⟨-((homologousChains.base (-m.chain)) : singularChain M.carrier 2), h0⟩ :
      homologousChains m.chain) = homologousChains.base m.chain from Subtype.ext (neg_neg _)]
  exact (congrArg (starRingEnd ℂ) hl).trans (Complex.conj_conj _)

/-- Functoriality: a map of surfaces that carries fundamental cycle to fundamental cycle, as an
orientation-preserving diffeomorphism does, induces for every bundle `Q` exactly one isometry
from the line of the pull-back of `Q` to that of `Q` that keeps the values at corresponding
choices of points; as values determine it, these isometries compose properly. -/
theorem existsUnique_lineBundle_pullback {M' : ClosedOrientedManifold 2}
    (m' : FundamentalCycle M') (ψ : C(M'.carrier, M.carrier))
    (h : singularChainPush 2 ψ m'.chain = m.chain) (Q : PrincipalBundleB G M.carrier) :
    ∃! A : (lineBundle α hα m').obj (Q.pullback ψ) ≃ₗᵢ[ℂ] (lineBundle α hα m).obj Q,
      ∀ (l : (lineBundle α hα m').obj (Q.pullback ψ)) (S : ∀ x, Q.proj ⁻¹' {x}),
        (A l : Q.line α m.chain).1 S (homologousChains.base m.chain) =
          (l : (Q.pullback ψ).line α m'.chain).1 (Q.pullbackPoints ψ S)
            (homologousChains.base m'.chain) := by
  obtain ⟨S₀⟩ := Q.nonempty_points
  let e := Q.lineEquiv hα m.chain Fact.out (fun _ hz => M.exists_boundary_eq hz) S₀
  let e' := (Q.pullback ψ).lineEquiv hα m'.chain Fact.out
    (fun _ hz => M'.exists_boundary_eq hz) (Q.pullbackPoints ψ S₀)
  let A : (lineBundle α hα m').obj (Q.pullback ψ) ≃ₗᵢ[ℂ] (lineBundle α hα m).obj Q :=
    ⟨e'.trans e.symm, fun l => by
      refine (norm_lineBundle_obj m.chain hα Q _ S₀ (homologousChains.base _)).trans ?_
      exact (congrArg norm (e.apply_symm_apply (e' l))).trans
        (norm_lineBundle_obj m'.chain hα (Q.pullback ψ) l _ (homologousChains.base _)).symm⟩
  refine ⟨A, fun l S => ?_, fun B hB => LinearIsometryEquiv.ext fun l => e.injective
    ((hB l S₀).trans (e.apply_symm_apply (e' l)).symm)⟩
  have hw := (congrArg Additive.toMul
    (Q.linearCombination_prismCochain_pullback α ψ S₀ S m'.chain))
  refine ((lineBundle_obj_apply_surface hα m Q (A l) S₀ S S).1).trans ?_
  refine Eq.trans ?_ (lineBundle_obj_apply m'.chain hα (Q.pullback ψ) l (Q.pullbackPoints ψ S₀)
    (Q.pullbackPoints ψ S) (homologousChains.base _)).symm
  exact congrArg₂ (fun (a : Circle) (b : ℂ) => (a : ℂ) * b)
    ((congrArg (fun c => Additive.toMul (Finsupp.linearCombination ℤ (Q.prismCochain α S₀ S) c))
      h.symm).trans hw.symm) (e.apply_symm_apply (e' l))

/-- Additivity: for a disjoint union of two surfaces, with the sum of the two fundamental cycles,
the product of values is a bilinear map of the lines of the two restrictions onto the line of the
bundle which multiplies the norms. -/
theorem exists_lineBundle_sum_tensor {M' : ClosedOrientedManifold 2} (m' : FundamentalCycle M')
    (Q : PrincipalBundleB G (M.sum M').carrier) :
    let i : C(M.carrier, (M.sum M').carrier) := ⟨Sum.inl, continuous_inl⟩
    let j : C(M'.carrier, (M.sum M').carrier) := ⟨Sum.inr, continuous_inr⟩
    ∃ (m'' : FundamentalCycle (M.sum M'))
      (μ : (lineBundle α hα m).obj (Q.pullback i) →ₗ[ℂ]
        (lineBundle α hα m').obj (Q.pullback j) →ₗ[ℂ] (lineBundle α hα m'').obj Q),
      m''.chain = singularChainPush 2 i m.chain + singularChainPush 2 j m'.chain ∧
        (∀ a b S, (μ a b : Q.line α m''.chain).1 S (homologousChains.base m''.chain) =
          (a : (Q.pullback i).line α m.chain).1 (Q.pullbackPoints i S)
              (homologousChains.base m.chain) *
            (b : (Q.pullback j).line α m'.chain).1 (Q.pullbackPoints j S)
              (homologousChains.base m'.chain)) ∧
        (∀ a b, ‖μ a b‖ = ‖a‖ * ‖b‖) ∧ ∀ c, ∃ a b, μ a b = c := by
  intro i j
  let m'' : FundamentalCycle (M.sum M') :=
    ⟨_, Manifold.IsFundamentalCycle.sum m.isFundamentalCycle m'.isFundamentalCycle⟩
  have hf : Fact (singularChainBoundary (M.sum M').carrier 2 m''.chain = 0) :=
    m''.fact_singularChainBoundary_chain
  have hb : singularChainBoundary (M.sum M').carrier 2 m''.chain = 0 := hf.out
  have h3 := fun (z : singularChain (M.sum M').carrier 3)
    (hz : singularChainBoundary (M.sum M').carrier 3 z = 0) => (M.sum M').exists_boundary_eq hz
  obtain ⟨μ, hμ⟩ := Q.exists_line_tensor hα hb h3 i j m.chain m'.chain rfl
  refine ⟨m'', μ, rfl, hμ, fun a b => ?_, fun c => ?_⟩
  · obtain ⟨S⟩ := Q.nonempty_points
    refine (norm_lineBundle_obj m''.chain hα Q (μ a b) S (homologousChains.base _)).trans ?_
    rw [hμ a b S, norm_mul]
    exact congrArg₂ (· * ·)
      (norm_lineBundle_obj m.chain hα (Q.pullback i) a _ (homologousChains.base _)).symm
      (norm_lineBundle_obj m'.chain hα (Q.pullback j) b _ (homologousChains.base _)).symm
  · obtain ⟨S⟩ := Q.nonempty_points
    let e := Q.lineEquiv hα m''.chain hb h3 S
    obtain ⟨a, ha⟩ := (Q.pullback i).exists_line_apply hα m.chain Fact.out
      (fun _ hz => M.exists_boundary_eq hz) (Q.pullbackPoints i S) (e c)
    obtain ⟨b, hb'⟩ := (Q.pullback j).exists_line_apply hα m'.chain Fact.out
      (fun _ hz => M'.exists_boundary_eq hz) (Q.pullbackPoints j S) 1
    exact ⟨a, b, e.injective ((hμ a b S).trans (by rw [ha, hb', mul_one]))⟩

/-- The sections on one isomorphism class form at most a line: a section is known on the whole
class from its value at one bundle. -/
theorem sections_lineBundle_surface_determined {Q R : PrincipalBundleB G M.carrier} (f : Q ⟶ R)
    (s : ModuleCat.sectionsSubmodule
      (lineBundle α hα m ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) :
    (lineBundle α hα m).map f (s.1 Q) = s.1 R :=
  (mem_sectionsSubmodule_lineBundle_iff m.chain hα s.1).1 s.2 Q R f

/-- The action as an invariant section.  For a `3`-manifold `W` with boundary `M` the line of the
boundary has, at every bundle over `W`, an element of norm one, and the morphisms of bundles over
`W` carry these elements into each other; so the automorphisms of a bundle over `W` act trivially
on the line of its restriction to the boundary. -/
theorem exists_invariant_lineBundle_boundary {H : Type} [Group H] {β : H → H → H → Circle}
    (hβ : groupCohomology.IsMulCocycle₃B β) {N : ClosedOrientedManifold 2} [IsEmpty N.carrier]
    {W : BordismB N M} {n : FundamentalCycle N} (z : W.FundamentalChain n m) :
    (∃ e : ∀ P : PrincipalBundleB H W.carrier, (lineBundle β hβ m).obj (P.pullback W.outEnd),
      (∀ P, ‖e P‖ = 1) ∧ ∀ (P P' : PrincipalBundleB H W.carrier) (φ : P ⟶ P'),
        (lineBundle β hβ m).map (φ.pullback W.outEnd) (e P) = e P') ∧
    ∀ (P : PrincipalBundleB H W.carrier) (φ : P ⟶ P)
      (l : (lineBundle β hβ m).obj (P.pullback W.outEnd)),
      (lineBundle β hβ m).map (φ.pullback W.outEnd) l = l := by
  have h0 := fun (c : singularChain N.carrier 3) (hc : singularChainBoundary N.carrier 3 c = 0) =>
    N.exists_boundary_eq hc
  have h1 := fun (c : singularChain M.carrier 3) (hc : singularChainBoundary M.carrier 3 c = 0) =>
    M.exists_boundary_eq hc
  choose u hu using fun P : PrincipalBundleB H W.carrier =>
    exists_lineBundle_obj_linearIsometryEquiv_of_isEmpty hβ n (P.pullback W.inEnd)
  let e := fun P : PrincipalBundleB H W.carrier =>
    P.chainAction β hβ z.toChainBetween ((u P).symm 1)
  have he1 : ∀ P, ‖e P‖ = 1 := fun P =>
    (P.norm_chainAction_apply h0 h1 hβ z.toChainBetween _).trans
      (((u P).symm.norm_map 1).trans norm_one)
  have he : ∀ (P P' : PrincipalBundleB H W.carrier) (φ : P ⟶ P'),
      (lineBundle β hβ m).map (φ.pullback W.outEnd) (e P) = e P' := fun P P' φ => by
    refine (chainAction_hom φ hβ z.toChainBetween _).symm.trans (congrArg _ ?_)
    refine (u P').injective (Eq.trans ?_ ((u P').apply_symm_apply 1).symm)
    obtain ⟨S⟩ := P.nonempty_points
    let S₀ := P.pullbackPoints W.inEnd S
    refine (hu P' _ ((φ.pullback W.inEnd).mapPoints S₀) (homologousChains.base _)).trans ?_
    refine (lineBundle_map_apply n.chain hβ (φ.pullback W.inEnd) _ S₀ _).trans ?_
    exact (hu P _ S₀ _).symm.trans ((u P).apply_symm_apply 1)
  refine ⟨⟨e, he1, he⟩, fun P φ l => ?_⟩
  obtain ⟨S⟩ := P.nonempty_points
  let S₁ := P.pullbackPoints W.outEnd S
  have h := bijective_lineBundle_obj_apply (y₀ := m.chain) hβ h1 (P.pullback W.outEnd) S₁
  let c : ℂ := (l : (P.pullback W.outEnd).line β m.chain).1 S₁ (homologousChains.base _) /
    (e P : (P.pullback W.outEnd).line β m.chain).1 S₁ (homologousChains.base _)
  have hne : (e P : (P.pullback W.outEnd).line β m.chain).1 S₁ (homologousChains.base _) ≠ 0 :=
    fun h0' => one_ne_zero (((he1 P).symm.trans
      (norm_lineBundle_obj m.chain hβ (P.pullback W.outEnd) (e P) S₁ _)).trans
      ((congrArg norm h0').trans norm_zero))
  have hl : l = c • e P := h.1 (div_mul_cancel₀ _ hne).symm
  rw [hl]
  exact (map_smul _ c (e P)).trans (congrArg (c • ·) (he P P φ))

end SurfaceProperties

section SurfacesAndTriangulations

/-- The lines are lines: for a fundamental cycle of a closed oriented surface, and likewise for
the cycle of an oriented triangulation of a surface, from which such cycles are computed. -/
theorem finrank_lineBundle_surface_and_triangulated :
    (∀ {Γ : Type} [Group Γ] {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
      {Y : BordismB.ClosedOrientedManifold 2} (y : BordismB.FundamentalCycle Y)
      (Q : PrincipalBundleB Γ Y.carrier), Module.finrank ℂ ((lineBundle ω hω y).obj Q) = 1) ∧
    ∀ {Γ : Type} [Group Γ] {X : Type} [TopologicalSpace X] {T : TriangulationB X}
      {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) (o : T.Orientation 2)
      (_ : ∀ s ∈ T.faces, s.card ≤ 3) (P : PrincipalBundleB Γ X),
      Module.finrank ℂ ((cycleLineBundle ω hω (o.cycle (ContinuousMap.id X))).obj P) = 1 :=
  ⟨fun hω _ y Q => finrank_lineBundle_obj_fundamentalCycle hω y Q,
    fun hω o hT P => finrank_lineBundle_obj_cycle hω o hT P⟩

/-- The inner product of the lines: on a surface the norm is the modulus of the value at any
choice of points and the fundamental cycle, and for every base cycle of a space the inner product
is the product of the values, conjugate-linear in the first, with no constant in front. -/
theorem inner_lineBundle_surface_and_cycle :
    (∀ {Γ : Type} [Group Γ] {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
      {Y : BordismB.ClosedOrientedManifold 2} (y : BordismB.FundamentalCycle Y)
      (Q : PrincipalBundleB Γ Y.carrier) (l : (lineBundle ω hω y).obj Q)
      (S : ∀ x, Q.proj ⁻¹' {x}),
      ‖l‖ = ‖(l : Q.line ω y.chain).1 S (homologousChains.base y.chain)‖) ∧
    ∀ {Γ : Type} [Group Γ] {X : Type} [TopologicalSpace X] {ω : Γ → Γ → Γ → Circle}
      (y₀ : singularChain X 2) [Fact (singularChainBoundary X 2 y₀ = 0)]
      (hω : groupCohomology.IsMulCocycle₃B ω) (P : PrincipalBundleB Γ X)
      (l l' : (cycleLineBundle ω hω y₀).obj P) (S : ∀ x, P.proj ⁻¹' {x}) (y : homologousChains y₀),
      inner ℂ l l' = (starRingEnd ℂ) ((l : P.line ω y₀).1 S y) * (l' : P.line ω y₀).1 S y :=
  ⟨fun hω _ y Q l S => norm_lineBundle_obj y.chain hω Q l S (homologousChains.base y.chain),
    fun y₀ _ hω P l l' S y => inner_lineBundle_obj y₀ hω P l l' S y⟩

end SurfacesAndTriangulations

end FiniteGauge

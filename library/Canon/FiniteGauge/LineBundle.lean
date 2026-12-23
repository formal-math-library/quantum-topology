/-
The hermitian line bundle of a group 3-cocycle over the groupoid of principal bundles on a closed
oriented surface.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Bordism.DisjointUnion
import Canon.Bordism.FundamentalCycle
import Canon.FiniteGauge.Transgression

/-!
# The line bundle of a group `3`-cocycle over the bundles on a surface

Let `ω` be a `3`-cocycle of a group `Γ` with values in the circle group and let `X` be a closed
oriented surface, with a singular cycle `y₀` that represents its fundamental class.  Freed and
Quinn attach to every principal `Γ`-bundle `P` over `X` a hermitian line `L_P`: the invariant
sections, over the classifying maps of `P`, of the integration lines of the pull-backs of the
cocycle, a homotopy of classifying maps acting by the exponential of the integral of the
cocycle over the homotopy.  The integration line of a singular cocycle `α` of the surface
consists of the complex functions `s` of the singular cycles that represent the fundamental
class, the cycles homologous to `y₀`, with `s (y + ∂a) = exp (2πi α(a)) * s y`.

This file gives the construction in the simplicial model of the classifying space, the nerve of
`Γ`.  A classifying map of `P` is a choice `S` of a point in every fibre of `P`; the pull-back
of `ω` along it is the singular `3`-cochain whose value on a tetrahedron is `ω` of the
transports of `P` along three edges; and the integral of `ω` over the homotopy between two
choices `S`, `S'`, on a cycle `y`, is the value on `y` of the cochain of the prism weights.  So
an element of `L_P` is a function `l` of a choice `S` and of a cycle `y` with

* `l S (y + ∂a) = ⟨S^*ω, a⟩ * l S y`, and
* `l S' y = ⟨θ(S, S'), y⟩ * l S y`.

`FiniteGauge.lineBundle` is this line bundle for a fundamental cycle of a closed oriented
surface (`BordismB.FundamentalCycle`).  The construction itself uses only a space with a base
cycle, a singular `2`-chain `y₀` with `∂y₀ = 0`, and is `FiniteGauge.cycleLineBundle` there: its
values are lines when the singular `3`-cycles of the space are boundaries.

## Main definitions

* `AlgebraicTopology.homologousChains y₀`: the singular chains homologous to `y₀`; for a cycle
  `y₀` that represents the fundamental class of a closed oriented manifold, the cycles that
  represent the fundamental class.
* `FiniteGauge.PrincipalBundleB.prismCochain P ω S S'`: the singular `2`-cochain of the prism
  weights between two choices of points.
* `FiniteGauge.PrincipalBundleB.line P ω y₀`: the space `L_P`, and
  `FiniteGauge.PrincipalBundleB.lineInner P ω y₀`, its hermitian inner product.
* `FiniteGauge.lineFunctor ω y₀`: the functor `P ↦ L_P` to the complex vector spaces.
* `FiniteGauge.cycleLineBundle ω hω y₀`: the functor `P ↦ L_P` to the hermitian vector spaces
  and their unitary isomorphisms, for a base cycle of any space.
* `FiniteGauge.lineBundle ω hω y`: the hermitian line bundle of a cocycle `ω` over the bundles
  on a closed oriented surface with fundamental cycle `y`.
-/

universe u v

open CategoryTheory Simplicial ComplexConjugate

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {d : ℕ}

/-- The singular `d`-chains homologous to the chain `y₀`: the chains `y` with `y - y₀ = ∂a` for
some integral singular `(d + 1)`-chain `a`.  When `y₀` is a cycle that represents the
fundamental class of a closed oriented manifold of dimension `d`, these are the cycles that
represent the fundamental class. -/
def homologousChains (y₀ : singularChain X d) : Set (singularChain X d) :=
  {y | ∃ a : singularChain X (d + 1), singularChainBoundary X (d + 1) a = y - y₀}

/-- The chain `y₀` itself, among the chains homologous to it. -/
def homologousChains.base (y₀ : singularChain X d) : homologousChains y₀ :=
  ⟨y₀, 0, by
    rw [map_zero]
    exact (sub_self _).symm⟩

end AlgebraicTopology

namespace BordismB

open scoped Manifold in
/-- The chain of a fundamental cycle of a closed oriented manifold is a cycle: its boundary is
carried by the boundary of the manifold, which is empty.  So the fundamental cycles of a closed
oriented surface are base cycles of `FiniteGauge.cycleLineBundle`. -/
instance FundamentalCycle.fact_singularChainBoundary_chain {m : ℕ}
    {Y : ClosedOrientedManifold m} (y : FundamentalCycle Y) :
    Fact (AlgebraicTopology.singularChainBoundary Y.carrier m y.chain = 0) := by
  obtain ⟨c, hc⟩ := y.isFundamentalCycle.2.1
  have : IsEmpty ((TopCat.toSSet.obj (TopCat.of ((𝓡 m).boundary Y.carrier))) _⦋m - 1⦌) :=
    ⟨fun s => Set.eq_empty_iff_forall_notMem.1
      ModelWithCorners.Boundaryless.boundary_eq_empty _
      (TopCat.toSSetObjEquiv _ _ s (stdSimplex.vertex 0)).2⟩
  exact ⟨by rw [← hc, Subsingleton.elim c 0, map_zero]⟩

/-- The chain of a fundamental cycle of the disjoint union of two closed oriented manifolds is
a cycle of the sum of the two spaces. -/
instance FundamentalCycle.fact_singularChainBoundary_chain_sum {m : ℕ}
    {Y Y' : ClosedOrientedManifold m} (y : FundamentalCycle (Y.sum Y')) :
    Fact (AlgebraicTopology.singularChainBoundary (Y.carrier ⊕ Y'.carrier) m y.chain = 0) :=
  y.fact_singularChainBoundary_chain

end BordismB

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The singular `2`-cochain of the prism between two choices `S`, `S'` of a point in every fibre
of the principal bundle `P`, with values in the circle group written additively: its value on
a singular `2`-simplex is the weight of the prism over the simplex between `S` and `S'`. -/
noncomputable def prismCochain (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (S S' : ∀ x, P.proj ⁻¹' {x}) : AlgebraicTopology.singularCochain X (Additive Circle) 2 :=
  fun σ => Additive.ofMul (P.prismWeight ω S S' σ)

/-- A morphism of principal bundles preserves the cochains of the bundles. -/
theorem charCochain_mapPoints {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) (ω : Γ → Γ → Γ → Circle)
    (S : ∀ x, P.proj ⁻¹' {x}) : Q.charCochain (f.mapPoints S) ω = P.charCochain S ω := by
  funext σ
  unfold charCochain
  rw [show Q.transport (f.mapPoints S) (SingularSimplex.vertexPath σ 0 1) = _ from
      transport_hom f S _,
    show Q.transport (f.mapPoints S) (SingularSimplex.vertexPath σ 1 2) = _ from
      transport_hom f S _,
    show Q.transport (f.mapPoints S) (SingularSimplex.vertexPath σ 2 3) = _ from
      transport_hom f S _]

/-- A morphism of principal bundles preserves the prism cochains. -/
theorem prismCochain_mapPoints {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) (ω : Γ → Γ → Γ → Circle)
    (S S' : ∀ x, P.proj ⁻¹' {x}) :
    Q.prismCochain ω (f.mapPoints S) (f.mapPoints S') = P.prismCochain ω S S' := by
  funext σ
  unfold prismCochain
  rw [prismWeight_mapPoints]

/-- The line `L_P` of the principal bundle `P`, for the base cycle `y₀`: the space of the
complex functions `l` of a choice `S` of a point in every fibre of `P` and of a singular chain
`y` homologous to `y₀`, a cycle that represents the fundamental class when `y₀` does, such that

* `l S y' = ⟨S^*ω, a⟩ * l S y` for every singular `3`-chain `a` with `y' = y + ∂a`, where
  `⟨S^*ω, a⟩` is the product, over the simplices of `a`, of `ω` of the transports of `P` along
  the edges `01`, `12`, `23` of the simplex relative to `S`, raised to the coefficient of the
  simplex; and
* `l S' y = ⟨θ(S, S'), y⟩ * l S y` for all choices `S`, `S'`, where `⟨θ(S, S'), y⟩` is the
  product, over the simplices of `y`, of the weight of the prism over the simplex between `S`
  and `S'`, raised to the coefficient of the simplex. -/
def line (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (y₀ : AlgebraicTopology.singularChain X 2) :
    Submodule ℂ ((∀ x, P.proj ⁻¹' {x}) → AlgebraicTopology.homologousChains y₀ → ℂ) where
  carrier := {l |
    (∀ (S : ∀ x, P.proj ⁻¹' {x}) (y y' : AlgebraicTopology.homologousChains y₀)
        (a : AlgebraicTopology.singularChain X 3),
        (y' : AlgebraicTopology.singularChain X 2) =
            y + AlgebraicTopology.singularChainBoundary X 3 a →
          l S y' = ((Additive.toMul
            (Finsupp.linearCombination ℤ (P.charCochain S ω) a) : Circle) : ℂ) * l S y) ∧
      ∀ (S S' : ∀ x, P.proj ⁻¹' {x}) (y : AlgebraicTopology.homologousChains y₀),
        l S' y = ((Additive.toMul
          (Finsupp.linearCombination ℤ (P.prismCochain ω S S') y) : Circle) : ℂ) * l S y}
  add_mem' := fun hl hl' =>
    ⟨fun S y y' a h => (congrArg₂ (· + ·) (hl.1 S y y' a h) (hl'.1 S y y' a h)).trans
      (mul_add _ _ _).symm,
    fun S S' y => (congrArg₂ (· + ·) (hl.2 S S' y) (hl'.2 S S' y)).trans (mul_add _ _ _).symm⟩
  zero_mem' := ⟨fun _ _ _ _ _ => (mul_zero _).symm, fun _ _ _ => (mul_zero _).symm⟩
  smul_mem' := fun c _ hl =>
    ⟨fun S y y' a h => (congrArg (c * ·) (hl.1 S y y' a h)).trans (mul_left_comm _ _ _),
    fun S S' y => (congrArg (c * ·) (hl.2 S S' y)).trans (mul_left_comm _ _ _)⟩

/-- The value of an element of `L_P` at a choice of points and a cycle is its value at any other
choice and the base cycle, times a complex number of modulus one. -/
theorem exists_line_apply_eq (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (y₀ : AlgebraicTopology.singularChain X 2) (S₀ S : ∀ x, P.proj ⁻¹' {x})
    (y : AlgebraicTopology.homologousChains y₀) :
    ∃ c : Circle, ∀ l : P.line ω y₀,
      l.1 S y = (c : ℂ) * l.1 S₀ (AlgebraicTopology.homologousChains.base y₀) := by
  obtain ⟨a, ha⟩ := y.2
  have ha' : (y : AlgebraicTopology.singularChain X 2) =
      (AlgebraicTopology.homologousChains.base y₀) +
        AlgebraicTopology.singularChainBoundary X 3 a := by
    rw [ha]
    exact (add_sub_cancel _ _).symm
  refine ⟨Additive.toMul (Finsupp.linearCombination ℤ (P.charCochain S ω) a) *
    Additive.toMul (Finsupp.linearCombination ℤ (P.prismCochain ω S₀ S)
      ((AlgebraicTopology.homologousChains.base y₀) : AlgebraicTopology.singularChain X 2)),
    fun l => ?_⟩
  rw [l.2.1 S (AlgebraicTopology.homologousChains.base y₀) y a ha',
    l.2.2 S₀ S (AlgebraicTopology.homologousChains.base y₀), Circle.coe_mul, mul_assoc]

/-- The hermitian inner product of the space `L_P`: `⟨l, l'⟩ = conj (l S y) * l' S y`, for a
choice `S` of a point in every fibre of `P` and a cycle `y`.  It does not depend on `S` and
`y`, the factors by which the values change being of modulus one. -/
@[instance_reducible]
noncomputable def lineInner (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (y₀ : AlgebraicTopology.singularChain X 2) : InnerProductSpace.Core ℂ (P.line ω y₀) where
  inner l l' :=
    conj (l.1 (Classical.choice P.nonempty_points) (AlgebraicTopology.homologousChains.base y₀)) *
      l'.1 (Classical.choice P.nonempty_points) (AlgebraicTopology.homologousChains.base y₀)
  conj_inner_symm l l' := by
    simp [mul_comm]
  re_inner_nonneg l := by
    change 0 ≤ (conj (l.1 _ _) * l.1 _ _).re
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  add_left l l' l'' := by
    change conj (l.1 _ _ + l'.1 _ _) * _ = _
    rw [map_add, add_mul]
  smul_left l l' c := by
    change conj (c * l.1 _ _) * _ = _
    rw [map_mul, mul_assoc]
  definite l h := by
    have h0 : l.1 (Classical.choice P.nonempty_points)
        (AlgebraicTopology.homologousChains.base y₀) = 0 := by
      have h' : conj (l.1 (Classical.choice P.nonempty_points)
            (AlgebraicTopology.homologousChains.base y₀)) *
          l.1 (Classical.choice P.nonempty_points)
            (AlgebraicTopology.homologousChains.base y₀) = 0 := h
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at h'
      exact h'
    refine Subtype.ext (funext fun S => funext fun y => ?_)
    obtain ⟨c, hc⟩ := P.exists_line_apply_eq ω y₀ (Classical.choice P.nonempty_points) S y
    rw [hc l, h0, mul_zero]
    rfl

/-- The space `L_P` of the principal bundle `P` as a hermitian vector space, with the inner
product `⟨l, l'⟩ = conj (l S y) * l' S y`. -/
noncomputable def lineSpace (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (y₀ : AlgebraicTopology.singularChain X 2) : HermitianSpace.{max u v} :=
  letI : NormedAddCommGroup (P.line ω y₀) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (P.lineInner ω y₀)
  letI : InnerProductSpace ℂ (P.line ω y₀) :=
    InnerProductSpace.ofCore (P.lineInner ω y₀).toCore
  ⟨P.line ω y₀⟩

/-- The inner product of `L_P` is `conj (l S y) * l' S y` for every choice `S` of a point in
every fibre and every cycle `y`. -/
theorem inner_lineSpace (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (y₀ : AlgebraicTopology.singularChain X 2) (l l' : P.lineSpace ω y₀)
    (S : ∀ x, P.proj ⁻¹' {x}) (y : AlgebraicTopology.homologousChains y₀) :
    inner ℂ l l' = conj (l.1 S y) * l'.1 S y := by
  obtain ⟨c, hc⟩ := P.exists_line_apply_eq ω y₀ (Classical.choice P.nonempty_points) S y
  change conj (l.1 (Classical.choice P.nonempty_points)
      (AlgebraicTopology.homologousChains.base y₀)) *
    l'.1 (Classical.choice P.nonempty_points) (AlgebraicTopology.homologousChains.base y₀) = _
  rw [hc l, hc l', map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self,
    Circle.normSq_coe, Complex.ofReal_one, one_mul]

/-- The norm of an element of `L_P` is its constant modulus. -/
theorem norm_lineSpace (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (y₀ : AlgebraicTopology.singularChain X 2) (l : P.lineSpace ω y₀)
    (S : ∀ x, P.proj ⁻¹' {x}) (y : AlgebraicTopology.homologousChains y₀) : ‖l‖ = ‖l.1 S y‖ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) l
  rw [P.inner_lineSpace ω y₀ l l S y, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at h
  have h2 : ‖l.1 S y‖ ^ 2 = ‖l‖ ^ 2 := Complex.ofReal_injective (by simpa using h)
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).symm

end PrincipalBundleB

open PrincipalBundleB in
/-- The functor `P ↦ L_P` from the principal `Γ`-bundles over `X` to the complex vector spaces:
a morphism `f : P ⟶ Q` acts by transport of structure, sending `l` to the function
`(S, y) ↦ l (f⁻¹ ∘ S, y)`. -/
noncomputable def lineFunctor {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]
    (ω : Γ → Γ → Γ → Circle) (y₀ : AlgebraicTopology.singularChain X 2) :
    PrincipalBundleB Γ X ⥤ ModuleCat.{max u v} ℂ where
  obj P := ModuleCat.of ℂ (P.line ω y₀)
  map {P Q} f := ModuleCat.ofHom
    { toFun := fun l => ⟨fun S y => l.1 ((inv f).mapPoints S) y,
        fun S y y' a h => by
          rw [← charCochain_mapPoints (inv f) ω S]
          exact l.2.1 ((inv f).mapPoints S) y y' a h,
        fun S S' y => by
          rw [← prismCochain_mapPoints (inv f) ω S S']
          exact l.2.2 ((inv f).mapPoints S) ((inv f).mapPoints S') y⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id P := by
    ext l S y
    change l.1 ((inv (𝟙 P)).mapPoints S) y = l.1 S y
    rw [IsIso.inv_id]
    rfl
  map_comp {P Q R} f g := by
    ext l S y
    change l.1 ((inv (f ≫ g)).mapPoints S) y = l.1 ((inv f).mapPoints ((inv g).mapPoints S)) y
    rw [IsIso.inv_comp]
    rfl

open PrincipalBundleB in
/-- The line bundle of the function `ω` of three group elements for the base cycle `y₀` of a
space `X`: the functor `P ↦ L_P` from the principal `Γ`-bundles over `X` to the hermitian vector
spaces and their unitary isomorphisms, a morphism `f` sending `l` to `(S, y) ↦ l (f⁻¹ ∘ S, y)`.
For a fundamental cycle of a closed oriented surface it is `FiniteGauge.lineBundle`. -/
noncomputable def cycleLineBundle {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]
    (ω : Γ → Γ → Γ → Circle) (_hω : groupCohomology.IsMulCocycle₃B ω)
    (y₀ : AlgebraicTopology.singularChain X 2)
    [Fact (AlgebraicTopology.singularChainBoundary X 2 y₀ = 0)] :
    PrincipalBundleB Γ X ⥤ HermitianSpace.{max u v} where
  obj P := P.lineSpace ω y₀
  map {P Q} f :=
    (⟨((lineFunctor ω y₀).mapIso (asIso f)).toLinearEquiv, fun l => by
      obtain ⟨S⟩ := Q.nonempty_points
      exact (Q.norm_lineSpace ω y₀ _ S (AlgebraicTopology.homologousChains.base y₀)).trans
        (P.norm_lineSpace ω y₀ l _ (AlgebraicTopology.homologousChains.base y₀)).symm⟩ :
      P.lineSpace ω y₀ ≃ₗᵢ[ℂ] Q.lineSpace ω y₀)
  map_id P := by
    apply LinearIsometryEquiv.ext
    intro l
    exact congrArg (fun φ => φ.hom l) ((lineFunctor ω y₀).map_id P)
  map_comp {P Q R} f g := by
    apply LinearIsometryEquiv.ext
    intro l
    exact congrArg (fun φ => φ.hom l) ((lineFunctor ω y₀).map_comp f g)

/-- The **hermitian line bundle** `Q ↦ L_Q` that a circle-valued `3`-cocycle `ω` of `Γ` defines
over the groupoid of principal `Γ`-bundles on a closed oriented surface `Y`, for a cycle `y`
that represents the fundamental class of `Y`: every value is a line, and every morphism of
bundles acts on the lines by a unitary isomorphism.

The line `L_Q` consists of the complex functions `l` of a classifying map of `Q`, that is, of a
choice `S` of a point in every fibre, and of a cycle that represents the fundamental class
(these are the cycles homologous to `y`), such that

* `l S (c + ∂a) = ⟨S^*ω, a⟩ * l S c` for every singular `3`-chain `a`: for a fixed `S` this is
  the integration line of the pull-back of the cocycle, whose value on a singular tetrahedron is
  `ω` of the transports of `Q` along the edges `01`, `12`, `23` relative to `S`;
* `l S' c = ⟨θ(S, S'), c⟩ * l S c` for all `S`, `S'`: the functions are the invariant sections
  over the classifying maps, the phase being the integral of `ω` over the homotopy from `S` to
  `S'`, the product over the triangles of `c` of the weights of the prisms over them.

Here `⟨φ, c⟩` is the product of the values of a cochain `φ` on the simplices of a chain `c`,
with the coefficients as exponents.  The inner product is `⟨l, l'⟩ = conj (l S c) * l' S c`,
the same for all `S` and `c`.  A bundle isomorphism `f` over the identity of `Y` acts as the
induced isometry of the functoriality of the lines: `l ↦ ((S, c) ↦ l (f⁻¹ ∘ S, c))`.

See more: freed-quinn-finite-gauge-group p.6 ; freed-quinn-finite-gauge-group p.7 ; freed-quinn-finite-gauge-group p.14
Convention: `d = 2` as in the source's §3; `BΓ` is the nerve of `Γ` and a classifying map a choice of a point in every fibre; the fundamental cycle only names the class, all give naturally isomorphic bundles; `Γ` may be infinite; morphisms cover the identity of `Y`. -/
noncomputable abbrev lineBundle {Γ : Type v} [Group Γ] (ω : Γ → Γ → Γ → Circle)
    (hω : groupCohomology.IsMulCocycle₃B ω) {Y : BordismB.ClosedOrientedManifold 2}
    (y : BordismB.FundamentalCycle Y) : PrincipalBundleB Γ Y.carrier ⥤ HermitianSpace.{v} :=
  cycleLineBundle ω hω y.chain

end FiniteGauge

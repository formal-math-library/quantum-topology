/-
The line bundle over the groupoid of principal bundles on a closed oriented surface attached to
a group 3-cocycle by transgression.
-/
import Canon.FiniteGauge.CharClass
import Canon.FiniteGauge.HermitianSpace
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.CharClass
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The transgression line bundle of a group `3`-cocycle over the bundles on a surface

Let `ω` be a `3`-cocycle of a group `Γ` with values in the circle group and let `X` be a closed
oriented surface, given as a space with a triangulation `T` and an orientation `o` of `T`.
Transgression of `ω` along `X` gives a hermitian line `L_P` for every principal `Γ`-bundle `P`
over `X`, and a unitary isomorphism `L_P → L_Q` for every morphism `P ⟶ Q`: a hermitian line
bundle over the groupoid of principal bundles.  It is given here in the simplicial model of the
classifying space, the nerve of `Γ`, in which a classifying map of `P` is a choice `S` of a
point in every fibre of `P`, and the homotopy between two such choices `S`, `S'` has an integral
over `[0, 1] × X`, the product over the triangles of `T` of the weights of the prisms between
`S` and `S'`.

## Main definitions

* `FiniteGauge.PrincipalBundleB.gaugeDiff P S S' x`: the group element by which `S' x` differs
  from `S x`.
* `FiniteGauge.PrincipalBundleB.prismWeight P ω S S' σ`: the weight of the prism over a singular
  triangle between `S` and `S'`.
* `FiniteGauge.PrincipalBundleB.transgressionPhase P ω o S S'`: the product of the prism weights
  over the triangles of `T`, with the signs of `o`.
* `FiniteGauge.PrincipalBundleB.transgressionLine P ω o`: the space `L_P` of invariant sections,
  and `FiniteGauge.PrincipalBundleB.transgressionInner P ω o`, its hermitian inner product.
* `FiniteGauge.transgression ω o`: the functor `P ↦ L_P` to the complex vector spaces.
* `FiniteGauge.transgressionLineBundle ω hω o`: the hermitian line bundle of a cocycle `ω`, a
  functor from the principal bundles to the hermitian vector spaces and their unitary
  isomorphisms.  Its invariant sections are Mathlib's `ModuleCat.sectionsSubmodule` of its
  composition with the functor that forgets the inner product.
-/

universe u v

namespace FiniteGauge

open CategoryTheory Simplicial ComplexConjugate

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The element `g` of the group by which the point `S' x` of the fibre over `x` differs from
the point `S x`: `S' x = S x · g`. -/
noncomputable def gaugeDiff (P : PrincipalBundleB Γ X) (S S' : ∀ x, P.proj ⁻¹' {x}) (x : X) : Γ :=
  MulOpposite.unop (P.isQuotientCoveringMap.fiberEquivGroup (S x) (S' x))

/-- The weight of the prism over a singular `2`-simplex `σ` between two choices `S`, `S'` of a
point in every fibre of the principal bundle `P`, for a function `ω` of three group elements:
`ω (h₀, a', b') * ω (a, h₁, b')⁻¹ * ω (a, b, h₂)`, where `a`, `b` are the transports of `P`
along the edges `01`, `12` of `σ` relative to `S`, `a'`, `b'` are those relative to `S'`, and
`h₀`, `h₁`, `h₂` are the group elements by which `S'` differs from `S` over the vertices of
`σ`.  These are the values of `ω` on the three tetrahedra `0 0' 1' 2'`, `0 1 1' 2'`, `0 1 2 2'`
of the prism over the triangle, with the signs `+`, `-`, `+`. -/
noncomputable def prismWeight (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (S S' : ∀ x, P.proj ⁻¹' {x}) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) : Circle :=
  ω (P.gaugeDiff S S' (SingularSimplex.toMap σ (stdSimplex.vertex 0)))
      (P.transport S' (SingularSimplex.vertexPath σ 0 1))
      (P.transport S' (SingularSimplex.vertexPath σ 1 2)) *
    (ω (P.transport S (SingularSimplex.vertexPath σ 0 1))
      (P.gaugeDiff S S' (SingularSimplex.toMap σ (stdSimplex.vertex 1)))
      (P.transport S' (SingularSimplex.vertexPath σ 1 2)))⁻¹ *
    ω (P.transport S (SingularSimplex.vertexPath σ 0 1))
      (P.transport S (SingularSimplex.vertexPath σ 1 2))
      (P.gaugeDiff S S' (SingularSimplex.toMap σ (stdSimplex.vertex 2)))

/-- The transgression phase between two choices `S`, `S'` of a point in every fibre of the
principal bundle `P` over a space with a triangulation `T` oriented by `o` in dimension `2`:
the product, over the triangles of `T`, of the weight of the prism over the triangle between
`S` and `S'`, raised to the sign of the triangle. -/
noncomputable def transgressionPhase (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {T : TriangulationB X} (o : T.Orientation 2) (S S' : ∀ x, P.proj ⁻¹' {x}) : Circle :=
  ∏ᶠ s : T.Simplex 2, P.prismWeight ω S S' s.toSSet ^ ((o.sign s : ℤˣ) : ℤ)

/-- The image, under a morphism `f` of principal bundles, of a choice `S` of a point in every
fibre. -/
def Hom.mapPoints {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) (S : ∀ x, P.proj ⁻¹' {x}) :
    ∀ x, Q.proj ⁻¹' {x} :=
  fun x => ⟨f.toFun (S x), (f.proj_toFun _).trans (S x).2⟩

/-- A morphism of principal bundles preserves the group elements by which two choices of points
differ. -/
theorem gaugeDiff_mapPoints {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q)
    (S S' : ∀ x, P.proj ⁻¹' {x}) (x : X) :
    Q.gaugeDiff (f.mapPoints S) (f.mapPoints S') x = P.gaugeDiff S S' x := by
  unfold gaugeDiff
  congr 1
  rw [Q.isQuotientCoveringMap.fiberEquivGroup_eq_iff]
  change f.toFun (S' x) = _ • f.toFun (S x)
  rw [← f.map_smul', P.isQuotientCoveringMap.fiberEquivGroup_smul_self]

/-- A morphism of principal bundles preserves the prism weights. -/
theorem prismWeight_mapPoints {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q) (ω : Γ → Γ → Γ → Circle)
    (S S' : ∀ x, P.proj ⁻¹' {x}) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    Q.prismWeight ω (f.mapPoints S) (f.mapPoints S') σ = P.prismWeight ω S S' σ := by
  unfold prismWeight
  simp only [gaugeDiff_mapPoints]
  rw [show Q.transport (f.mapPoints S) (SingularSimplex.vertexPath σ 0 1) = _ from
      transport_hom f S _,
    show Q.transport (f.mapPoints S) (SingularSimplex.vertexPath σ 1 2) = _ from
      transport_hom f S _,
    show Q.transport (f.mapPoints S') (SingularSimplex.vertexPath σ 0 1) = _ from
      transport_hom f S' _,
    show Q.transport (f.mapPoints S') (SingularSimplex.vertexPath σ 1 2) = _ from
      transport_hom f S' _]

/-- A morphism of principal bundles preserves the transgression phases. -/
theorem transgressionPhase_mapPoints {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q)
    (ω : Γ → Γ → Γ → Circle) {T : TriangulationB X} (o : T.Orientation 2)
    (S S' : ∀ x, P.proj ⁻¹' {x}) :
    Q.transgressionPhase ω o (f.mapPoints S) (f.mapPoints S') = P.transgressionPhase ω o S S' := by
  unfold transgressionPhase
  simp only [prismWeight_mapPoints]

/-- The line `L_P` of the principal bundle `P`: the space of the complex functions `l` on the
choices `S` of a point in every fibre of `P` such that `l S' = θ(S, S') * l S` for all choices
`S`, `S'`, where `θ(S, S')` is the transgression phase. -/
def transgressionLine (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle) {T : TriangulationB X}
    (o : T.Orientation 2) : Submodule ℂ ((∀ x, P.proj ⁻¹' {x}) → ℂ) where
  carrier := {l | ∀ S S', l S' = (P.transgressionPhase ω o S S' : ℂ) * l S}
  add_mem' := fun {a b} ha hb S S' => by
    rw [Pi.add_apply, Pi.add_apply, ha S S', hb S S', mul_add]
  zero_mem' := fun S S' => by rw [Pi.zero_apply, Pi.zero_apply, mul_zero]
  smul_mem' := fun c l hl S S' => by
    rw [Pi.smul_apply, Pi.smul_apply, hl S S', smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- Every fibre of a principal bundle has a point, so a point can be chosen in every fibre. -/
theorem nonempty_points (P : PrincipalBundleB Γ X) : Nonempty (∀ x, P.proj ⁻¹' {x}) :=
  ⟨fun x => ⟨(P.isQuotientCoveringMap.surjective x).choose,
    (P.isQuotientCoveringMap.surjective x).choose_spec⟩⟩

/-- The hermitian inner product of the space `L_P`: `⟨l, l'⟩ = conj (l S) * l' S`, for a choice
`S` of a point in every fibre of `P`.  It does not depend on `S`, the transgression phases
being of modulus one. -/
@[instance_reducible]
noncomputable def transgressionInner (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {T : TriangulationB X} (o : T.Orientation 2) :
    InnerProductSpace.Core ℂ (P.transgressionLine ω o) where
  inner l l' := conj (l.1 (Classical.choice P.nonempty_points)) *
    l'.1 (Classical.choice P.nonempty_points)
  conj_inner_symm l l' := by
    simp [mul_comm]
  re_inner_nonneg l := by
    change 0 ≤ (conj (l.1 _) * l.1 _).re
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  add_left l l' l'' := by
    change conj (l.1 _ + l'.1 _) * _ = _
    rw [map_add, add_mul]
  smul_left l l' c := by
    change conj (c * l.1 _) * _ = _
    rw [map_mul, mul_assoc]
  definite l h := by
    have h0 : l.1 (Classical.choice P.nonempty_points) = 0 := by
      have h' : conj (l.1 (Classical.choice P.nonempty_points)) *
          l.1 (Classical.choice P.nonempty_points) = 0 := h
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at h'
      exact h'
    refine Subtype.ext (funext fun S => ?_)
    rw [l.2 (Classical.choice P.nonempty_points) S, h0, mul_zero]
    rfl

/-- The space `L_P` of the principal bundle `P` as a hermitian vector space, with the inner
product `⟨l, l'⟩ = conj (l S) * l' S`. -/
noncomputable def transgressionSpace (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {T : TriangulationB X} (o : T.Orientation 2) : HermitianSpace.{max u v} :=
  letI : NormedAddCommGroup (P.transgressionLine ω o) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (P.transgressionInner ω o)
  letI : InnerProductSpace ℂ (P.transgressionLine ω o) :=
    InnerProductSpace.ofCore (P.transgressionInner ω o).toCore
  ⟨P.transgressionLine ω o⟩

/-- The inner product of `L_P` is `conj (l S) * l' S` for every choice `S` of a point in every
fibre. -/
theorem inner_transgressionSpace (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {T : TriangulationB X} (o : T.Orientation 2) (l l' : P.transgressionSpace ω o)
    (S : ∀ x, P.proj ⁻¹' {x}) : inner ℂ l l' = conj (l.1 S) * l'.1 S := by
  change conj (l.1 (Classical.choice P.nonempty_points)) *
    l'.1 (Classical.choice P.nonempty_points) = _
  rw [l.2 (Classical.choice P.nonempty_points) S, l'.2 (Classical.choice P.nonempty_points) S,
    map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe,
    Complex.ofReal_one, one_mul]

/-- The norm of an element of `L_P` is its constant modulus. -/
theorem norm_transgressionSpace (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {T : TriangulationB X} (o : T.Orientation 2) (l : P.transgressionSpace ω o)
    (S : ∀ x, P.proj ⁻¹' {x}) : ‖l‖ = ‖l.1 S‖ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) l
  rw [P.inner_transgressionSpace ω o l l S, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at h
  have h2 : ‖l.1 S‖ ^ 2 = ‖l‖ ^ 2 := Complex.ofReal_injective (by simpa using h)
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).symm

end PrincipalBundleB

open PrincipalBundleB in
/-- The functor `P ↦ L_P` from the principal `Γ`-bundles over `X` to the complex vector spaces:
a morphism `f : P ⟶ Q` acts by transport of structure, sending `l` to the function
`S ↦ l (f⁻¹ ∘ S)`. -/
noncomputable def transgression {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]
    (ω : Γ → Γ → Γ → Circle) {T : TriangulationB X} (o : T.Orientation 2) :
    PrincipalBundleB Γ X ⥤ ModuleCat.{max u v} ℂ where
  obj P := ModuleCat.of ℂ (P.transgressionLine ω o)
  map {P Q} f := ModuleCat.ofHom
    { toFun := fun l => ⟨fun S => l.1 ((inv f).mapPoints S), fun S S' =>
        (l.2 ((inv f).mapPoints S) ((inv f).mapPoints S')).trans
          (congrArg (fun z : Circle => (z : ℂ) * l.1 ((inv f).mapPoints S))
            (transgressionPhase_mapPoints (inv f) ω o S S'))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id P := by
    ext l S
    change l.1 ((inv (𝟙 P)).mapPoints S) = l.1 S
    rw [IsIso.inv_id]
    rfl
  map_comp {P Q R} f g := by
    ext l S
    change l.1 ((inv (f ≫ g)).mapPoints S) = l.1 ((inv f).mapPoints ((inv g).mapPoints S))
    rw [IsIso.inv_comp]
    rfl

open PrincipalBundleB in
/-- The hermitian line bundle `L_ω` over the groupoid of principal `Γ`-bundles on a closed
oriented surface that transgression attaches to a circle-valued `3`-cocycle `ω` of `Γ`: a
functor from the principal `Γ`-bundles over `X` to the hermitian vector spaces and their
unitary isomorphisms, whose values are lines.  The surface is a space `X` with a triangulation
`T` and an orientation `o` of `T`.

See more: freed-quinn-finite-gauge-group p.6
Convention: the standard lattice form, on a surface or any space given with an oriented triangulation: `ω` is the cocycle on the nerve of `Γ`, classifying maps are choices of a point in every fibre, the cycle trivialises the integration lines; only its class matters, up to natural unitary isomorphism.

The line `L_P` of a bundle `P` consists of the complex functions `l` on the choices `S` of a
point in every fibre of `P`, the classifying maps of `P`, with `l S' = θ(S, S') * l S` for all
`S`, `S'`: the invariant sections.  Its inner product is `⟨l, l'⟩ = conj (l S) * l' S`, the
same for all `S`.  The phase `θ(S, S')`, the integral of `ω` over the homotopy from `S` to
`S'`, is the product, over the triangles of `T` with the signs of `o` as exponents, of the
prism weights `ω (h₀, a', b') * ω (a, h₁, b')⁻¹ * ω (a, b, h₂)`: `a`, `b` are the transports
of `P` along the edges `01`, `12` of the triangle relative to `S`, `a'`, `b'` those relative to
`S'`, and `S'` is `S` moved by `h_i` over the vertex `i`.  A morphism `f` sends `l` to
`S ↦ l (f⁻¹ ∘ S)`. -/
noncomputable def transgressionLineBundle {Γ : Type v} [Group Γ] {X : Type u}
    [TopologicalSpace X] (ω : Γ → Γ → Γ → Circle) (_hω : groupCohomology.IsMulCocycle₃B ω)
    {T : TriangulationB X} (o : T.Orientation 2) :
    PrincipalBundleB Γ X ⥤ HermitianSpace.{max u v} where
  obj P := P.transgressionSpace ω o
  map {P Q} f :=
    (⟨((transgression ω o).mapIso (asIso f)).toLinearEquiv, fun l => by
      obtain ⟨S⟩ := Q.nonempty_points
      exact (Q.norm_transgressionSpace ω o _ S).trans
        (P.norm_transgressionSpace ω o l _).symm⟩ :
      P.transgressionSpace ω o ≃ₗᵢ[ℂ] Q.transgressionSpace ω o)
  map_id P := by
    apply LinearIsometryEquiv.ext
    intro l
    exact congrArg (fun φ => φ.hom l) ((transgression ω o).map_id P)
  map_comp {P Q R} f g := by
    apply LinearIsometryEquiv.ext
    intro l
    exact congrArg (fun φ => φ.hom l) ((transgression ω o).map_comp f g)

end FiniteGauge

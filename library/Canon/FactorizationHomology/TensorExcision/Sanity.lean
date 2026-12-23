/-
Tests for the ∞-category of the homology theories for topological manifolds, the symmetric
monoidal functors that satisfy ⊗-excision.
-/
import Canon.FactorizationHomology.Basic.Sanity
import Canon.FactorizationHomology.TensorExcision

/-!
# Tests for `FactorizationHomology.TensorExcisiveFunctor`

A vertex `F` of `TensorExcisiveFunctor n q`, a homology theory for topological `n`-manifolds,
is a vertex of the simplicial set of maps from `MfldOp n` to `V`; the map that it is,
`TensorExcisiveFunctor.toHom n q F`, is the functor underlying `F`.

* The vertices are the symmetric monoidal functors that satisfy ⊗-excision
  (`TensorExcisiveFunctor.exists_eq_iff`), and the ∞-category is that of homology theories
  (`tensorExcisiveFunctor_eq_homologyTheory`).
* Every vertex sends the empty manifold to a unit and disjoint unions to tensor products.
* With values in truth values, where the tensor product is disjunction, a symmetric monoidal
  invariant is a vertex exactly when, for every collar-gluing, the manifold has the property
  only if one of the two pieces has it (`TensorExcisiveFunctor.exists_eq_ofInvariant_iff_or`):
  the property of being non-empty is one, and the property of admitting no injective real
  function, which the circle has and its two arcs have not, is a symmetric monoidal functor
  that is no vertex.
* With values in sets under disjoint union, the set of connected components is a vertex.
* With values in sets under the cartesian product, a commutative monoid `A` gives the vertex
  `M ↦ (π₀ M →₀ A)`, whose value on a collar-gluing is the relative tensor product of its
  values on the two pieces over its value on the collar, and not their pushout.
* With values in the symmetric monoidal groupoid of an abelian group, every functor over the
  nerve of pointed finite sets is a vertex.
-/

namespace FactorizationHomology

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

section General

variable (n : ℕ) {V : SSet.{u+1}} (q : V ⟶ NFin.{u+1}) [IsSymmetricMonoidal q]

/-- The ∞-category of the functors that satisfy ⊗-excision is the ∞-category of homology
theories. -/
theorem tensorExcisiveFunctor_eq_homologyTheory :
    TensorExcisiveFunctor n q = HomologyTheory n q :=
  rfl

/-- The functor underlying a vertex is the functor underlying the homology theory. -/
theorem TensorExcisiveFunctor.toHom_eq (F : (TensorExcisiveFunctor n q).obj _⦋0⦌) :
    TensorExcisiveFunctor.toHom n _ F = HomologyTheory.toHom n q F :=
  rfl

/-- The functor underlying a vertex is a symmetric monoidal functor from `n`-manifolds to
`V`. -/
theorem TensorExcisiveFunctor.isSymMonFunctor (F : (TensorExcisiveFunctor n q).obj _⦋0⦌) :
    IsSymMonFunctor (MfldOp.proj n) q (TensorExcisiveFunctor.toHom n _ F) :=
  HomologyTheory.isSymMonFunctor_toHom n q F

/-- The vertices are the symmetric monoidal functors that satisfy ⊗-excision: a map `G` from
`MfldOp n` to `V` underlies a vertex exactly when it is excisive. -/
theorem TensorExcisiveFunctor.exists_eq_iff (G : MfldOp.{u} n ⟶ V) :
    (∃ F : (TensorExcisiveFunctor n q).obj _⦋0⦌,
      TensorExcisiveFunctor.toHom n _ F = G) ↔ IsExcisive n q G :=
  ⟨fun ⟨F, hF⟩ => hF ▸ HomologyTheory.isExcisive_toHom n q F,
    fun h => HomologyTheory.exists_toHom_eq_of_isExcisive n q h.1 h⟩

/-- A vertex is determined by its underlying functor. -/
theorem TensorExcisiveFunctor.toHom_injective :
    Function.Injective (TensorExcisiveFunctor.toHom n q) :=
  HomologyTheory.toHom_injective n q

/-- Property, for every target: the functor underlying a vertex sends an empty manifold to a
unit object of `V`, the target of a coCartesian edge of `V` whose source lies over `⟨0⟩`. -/
theorem TensorExcisiveFunctor.exists_isCoCartesianEdge_app_pt_of_isEmpty
    (F : (TensorExcisiveFunctor n q).obj _⦋0⦌) (M : Mfld.{u} n) [IsEmpty M] :
    ∃ e : V _⦋1⦌, IsCoCartesianEdge q e ∧
      V.δ 0 e = (TensorExcisiveFunctor.toHom n _ F).app _ (MfldOp.pt M) ∧
      q.app _ (V.δ 1 e) = NFin.pt 0 :=
  HomologyTheory.exists_isCoCartesianEdge_toHom_app_pt_of_isEmpty n q F M

/-- Property, for every target: the functor underlying a vertex sends a disjoint union to a
tensor product: `F(M ⊔ N)` is a tensor product of `F(M)` and `F(N)`. -/
theorem TensorExcisiveFunctor.isTensorProductOf_app_pt_sum
    (F : (TensorExcisiveFunctor n q).obj _⦋0⦌) (M N : Mfld.{u} n) :
    IsTensorProductOf q ((TensorExcisiveFunctor.toHom n _ F).app _ (MfldOp.pt M))
      ((TensorExcisiveFunctor.toHom n _ F).app _ (MfldOp.pt N))
      ((TensorExcisiveFunctor.toHom n _ F).app _
        (MfldOp.pt ⟨TopCat.of (M ⊕ N), M.2.sum N.2⟩)) :=
  HomologyTheory.isTensorProductOf_toHom_app_pt_sum n q F M N

end General

section TruthValues

open IsExcisive

variable {n : ℕ} (P : Mfld.{u} n → Prop) (hP : ∀ ⦃M N : Mfld.{u} n⦄, (M ⟶ N) → P M → P N)

/-- The formula of the source, with values in truth values, where the tensor product is
disjunction.  Let `P` be a property of manifolds inherited along embeddings such that a
disjoint union has it only if one of the two summands has it, and such that the map
`(M_i) ↦ (P M_i)` is a symmetric monoidal functor.  This functor underlies a vertex exactly
when, for every collar-gluing `f` of a manifold `M` with finitary pieces, `M` has the property
only if one of the two pieces `f ⁻¹' [-1, 1)` and `f ⁻¹' (-1, 1]` has it. -/
theorem TensorExcisiveFunctor.exists_eq_ofInvariant_iff_or
    (hmon : IsSymMonFunctor (MfldOp.proj n) PropFam.proj.{u+1} (MfldOp.ofInvariant P hP))
    (hadd : ∀ M N : Mfld.{u} n, P ⟨TopCat.of (M ⊕ N), M.2.sum N.2⟩ → P M ∨ P N) :
    (∃ F : (TensorExcisiveFunctor n PropFam.proj.{u+1}).obj _⦋0⦌,
      TensorExcisiveFunctor.toHom n _ F = MfldOp.ofInvariant P hP) ↔
      ∀ (M : Mfld.{u} n) (f : C(M, ℝ)), IsCollarGluing n f →
        ∀ (h₁ : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
          (h₂ : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1)),
          IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) →
          P M → P ⟨TopCat.of (f ⁻¹' Set.Ico (-1 : ℝ) 1), h₁⟩ ∨
            P ⟨TopCat.of (f ⁻¹' Set.Ioc (-1 : ℝ) 1), h₂⟩ :=
  (TensorExcisiveFunctor.exists_eq_iff n PropFam.proj _).trans
    (isExcisive_ofInvariant_iff_or P hP hmon hadd)

variable (n) in
/-- Example: with values in truth values, the property of being non-empty underlies a vertex:
a non-empty manifold glued from two pieces has a non-empty piece. -/
theorem TensorExcisiveFunctor.exists_eq_ofInvariant_nonempty :
    ∃ F : (TensorExcisiveFunctor n PropFam.proj.{u+1}).obj _⦋0⦌,
      TensorExcisiveFunctor.toHom n _ F =
        MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
          fun _ _ g h => h.map fun x => g.1 x :=
  HomologyTheory.exists_toHom_eq_ofInvariant_nonempty n

/-- Example (the circle cut into two arcs).  Let `P` be a property of `1`-manifolds inherited
along embeddings such that a disjoint union has it only if one of the two summands has it.  If
the invariant `P` underlies a vertex and the circle has the property, then the line has it:
the height function of the circle is a collar-gluing, and its two pieces are open arcs. -/
theorem TensorExcisiveFunctor.ofInvariant_euclidean_of_addCircle (P : Mfld.{0} 1 → Prop)
    (hP : ∀ ⦃M N : Mfld.{0} 1⦄, (M ⟶ N) → P M → P N)
    (hadd : ∀ M N : Mfld.{0} 1, P ⟨TopCat.of (M ⊕ N), M.2.sum N.2⟩ → P M ∨ P N)
    (F : (TensorExcisiveFunctor 1 PropFam.proj.{1}).obj _⦋0⦌)
    (hF : TensorExcisiveFunctor.toHom 1 _ F = MfldOp.ofInvariant P hP)
    (hS : P ⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩) :
    P ⟨TopCat.of (EuclideanSpace ℝ (Fin 1)), isFinitaryManifold_euclidean 1⟩ :=
  ofInvariant_euclidean_of_isExcisive_of_addCircle P hP hadd
    (hF ▸ HomologyTheory.isExcisive_toHom 1 _ F) hS

/-- Non-example among symmetric monoidal functors: with values in truth values, the property
of a `1`-manifold of admitting no injective continuous real function is a symmetric monoidal
functor, but it underlies no vertex: it does not satisfy ⊗-excision for the circle cut by its
height function, since the circle has the property and its two arcs have not. -/
theorem TensorExcisiveFunctor.isSymMonFunctor_and_not_exists_eq_noInjection :
    IsSymMonFunctor (MfldOp.proj 1) PropFam.proj.{1}
        (MfldOp.ofInvariant (fun M : Mfld.{0} 1 => ¬ ∃ g : C(M, ℝ), Function.Injective g)
          fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩) ∧
      ¬ ∃ F : (TensorExcisiveFunctor 1 PropFam.proj.{1}).obj _⦋0⦌,
        TensorExcisiveFunctor.toHom 1 _ F =
          MfldOp.ofInvariant (fun M : Mfld.{0} 1 => ¬ ∃ g : C(M, ℝ), Function.Injective g)
            fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩ :=
  HomologyTheory.isSymMonFunctor_and_not_exists_toHom_eq

end TruthValues

section Sets

variable (n : ℕ)

/-- Example with a target that is not a poset: with values in sets, where the tensor product is
the disjoint union, the set of connected components underlies a vertex. -/
theorem TensorExcisiveFunctor.exists_eq_components :
    ∃ F : (TensorExcisiveFunctor n TypeFam.proj).obj _⦋0⦌,
      TensorExcisiveFunctor.toHom n _ F = MfldOp.components n :=
  HomologyTheory.exists_toHom_eq_components n

/-- Value: the vertex of connected components sends a manifold `M` to a family with as many
points as `M` has connected components. -/
theorem TensorExcisiveFunctor.card_total_app_pt
    (F : (TensorExcisiveFunctor n TypeFam.proj).obj _⦋0⦌)
    (hF : TensorExcisiveFunctor.toHom n _ F = MfldOp.components n) (M : Mfld.{0} n) :
    Nat.card (nerveEquiv ((TensorExcisiveFunctor.toHom n _ F).app _
      (MfldOp.pt M))).total = Nat.card (ConnectedComponents M) :=
  HomologyTheory.card_total_toHom_app_pt n F hF M

variable (A : Type) [AddCommMonoid A]

/-- Example with a target whose tensor product is not the coproduct and which is not thin: a
commutative monoid `A` gives a vertex with values in sets with the cartesian product,
`M ↦ (π₀ M →₀ A)`, the finitely supported functions from the connected components of `M` to
`A`. -/
theorem TensorExcisiveFunctor.exists_eq_components_comp_nerveMap_free :
    ∃ F : (TensorExcisiveFunctor n TypeProd.proj).obj _⦋0⦌,
      TensorExcisiveFunctor.toHom n _ F =
        MfldOp.components n ≫ nerveMap (TypeProd.free A) :=
  HomologyTheory.exists_toHom_eq_components_comp_nerveMap_free n A

/-- The source's formula for excision, in sets with the cartesian product, where the relative
tensor product of two sets with an action of a monoid is the quotient of their product by the
equivalence relation generated by `(a · c, b) ∼ (a, c · b)`.  Let `F` be a vertex whose
underlying functor is `M ↦ (π₀ M →₀ A)`, let `f` be a collar-gluing of `M`, and let `X₀`,
`X₁`, `X₂` be the objects of the diagram of preimages of `f` at the collar `(-1, 1)` and at
the two pieces `[-1, 1)` and `(-1, 1]`.  The value of `F` on `M` is the set `π₀ M →₀ A`, and
this set is the relative tensor product of the sets `π₀ (f ⁻¹' [-1, 1)) →₀ A` and
`π₀ (f ⁻¹' (-1, 1]) →₀ A` over the commutative monoid `π₀ (f ⁻¹' (-1, 1)) →₀ A`, through the
maps of connected components induced by the inclusions. -/
theorem TensorExcisiveFunctor.app_pt_eq_and_isFinsuppRelTensorAt
    (F : (TensorExcisiveFunctor n TypeProd.proj).obj _⦋0⦌)
    (hF : TensorExcisiveFunctor.toHom n _ F =
      MfldOp.components n ≫ nerveMap (TypeProd.free A)) {M : Mfld.{0} n} (f : C(M, ℝ))
    (hf : IsCollarGluing n f) {X₀ X₁ X₂ : IsExcisive.DiscLikeIndex n f}
    (h₀ : X₀.down.1 = Set.Ioo (-1 : ℝ) 1) (h₁ : X₁.down.1 = Set.Ico (-1 : ℝ) 1)
    (h₂ : X₂.down.1 = Set.Ioc (-1 : ℝ) 1) (a₁ : X₀ ⟶ X₁) (a₂ : X₀ ⟶ X₂) :
    (TensorExcisiveFunctor.toHom n _ F).app _ (MfldOp.pt M) =
        nerveEquiv.symm (TypeProd.single.obj (ConnectedComponents M →₀ A)) ∧
      IsFinsuppRelTensorAt n f A a₁ a₂ :=
  HomologyTheory.toHom_app_pt_eq_and_isFinsuppRelTensorAt n A F hF f hf h₀ h₁ h₂ a₁ a₂

/-- In sets with the cartesian product the source's formula for excision is not a pushout.
Let `F` be a vertex whose underlying functor is `M ↦ (π₀ M →₀ A)`, for a commutative monoid
`A` with more than one element, and let `f` be a real function on `M` with the two values
`-1` and `1` only, both taken: a collar-gluing with empty collar, which cuts `M` into two
disjoint non-empty open pieces.  Whatever object `X₀` of the diagram of preimages is taken as
corner, the sets `π₀ (-) →₀ A` of the preimage of `X₀`, of the two pieces and of `M` do not
form a pushout square of sets. -/
theorem TensorExcisiveFunctor.app_pt_eq_and_not_isFinsuppPushoutAt [Nontrivial A]
    (F : (TensorExcisiveFunctor n TypeProd.proj).obj _⦋0⦌)
    (hF : TensorExcisiveFunctor.toHom n _ F =
      MfldOp.components n ≫ nerveMap (TypeProd.free A)) {M : Mfld.{0} n} (f : C(M, ℝ))
    (h : ∀ z, f z = -1 ∨ f z = 1) {x y : M} (hx : f x = -1) (hy : f y = 1)
    {X₀ X₁ X₂ : IsExcisive.DiscLikeIndex n f} (h₁ : X₁.down.1 = Set.Ico (-1 : ℝ) 1)
    (h₂ : X₂.down.1 = Set.Ioc (-1 : ℝ) 1) (a₁ : X₀ ⟶ X₁) (a₂ : X₀ ⟶ X₂) :
    IsCollarGluing n f ∧
      (TensorExcisiveFunctor.toHom n _ F).app _ (MfldOp.pt M) =
        nerveEquiv.symm (TypeProd.single.obj (ConnectedComponents M →₀ A)) ∧
      ¬ IsFinsuppPushoutAt n f A a₁ a₂ :=
  HomologyTheory.toHom_app_pt_eq_and_not_isFinsuppPushoutAt n A F hF f h hx hy h₁ h₂ a₁ a₂

end Sets

section Deloop

variable (n : ℕ)

/-- Example with a target in which every edge is coCartesian: with values in the symmetric
monoidal groupoid of an abelian group, every map from `MfldOp n` over the nerve of pointed
finite sets underlies a vertex. -/
theorem TensorExcisiveFunctor.exists_eq_of_comp_proj_deloop {A : Type} [AddCommGroup A]
    (G : MfldOp.{0} n ⟶ nerve (DeloopFam A)) (hG : G ≫ DeloopFam.proj = MfldOp.proj n) :
    ∃ F : (TensorExcisiveFunctor n (DeloopFam.proj (A := A))).obj _⦋0⦌,
      TensorExcisiveFunctor.toHom n _ F = G :=
  HomologyTheory.exists_toHom_eq_of_comp_proj_deloop n G hG

end Deloop

section Trivial

variable (n : ℕ)

/-- Non-example: for the identity of `N(Fin_*)`, the constant map at the vertex `⟨1⟩` underlies
no vertex: it is not a symmetric monoidal functor, since the empty family of manifolds lies
over `⟨0⟩`. -/
theorem TensorExcisiveFunctor.not_exists_eq_const_one :
    ¬ ∃ F : (TensorExcisiveFunctor n (𝟙 NFin.{u+1})).obj _⦋0⦌,
      TensorExcisiveFunctor.toHom n _ F = SSet.const (NFin.pt 1) :=
  fun ⟨F, hF⟩ => not_isExcisive_const_one n (hF ▸ HomologyTheory.isExcisive_toHom n _ F)

end Trivial

end FactorizationHomology

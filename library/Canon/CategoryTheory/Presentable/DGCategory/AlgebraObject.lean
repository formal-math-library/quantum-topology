import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Canon.CategoryTheory.Monoidal.AlgebraObject

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

/-- A morphism `f : [m] ⟶ [n]` of `Δ` is *convex* (inert): `f j = f 0 + j` for every
`j`, that is `f` is injective with image the interval `{f 0, …, f 0 + m}`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing [L4, 1.1.14].
Catalogue: rt-def-algebra-object. -/
def SimplexCategory.IsConvex {x y : SimplexCategory} (f : x ⟶ y) : Prop :=
  ∀ j : Fin (x.len + 1), (f.toOrderHom j : ℕ) = f.toOrderHom 0 + j

namespace SSet

/-- The nerve `N(Δᵒᵖ)` of the opposite simplex category, at universe `u`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12, prose), citing [L4, 1.1].
Catalogue: rt-def-monoidal-∞-category. -/
abbrev nerveSimplexCategoryOp : SSet.{u} := nerve (AsSmall.{u} SimplexCategoryᵒᵖ)

/-- The vertex `[n]` of `N(Δᵒᵖ)`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12, prose), citing [L4, 1.1].
Catalogue: rt-def-monoidal-∞-category. -/
def nerveSimplexCategoryOp.vertex (n : ℕ) : nerveSimplexCategoryOp.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋n⦌))

/-- The edge `[n] ⟶ [m]` of `N(Δᵒᵖ)` given by a morphism `f : [m] ⟶ [n]` of `Δ`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12, prose), citing [L4, 1.1].
Catalogue: rt-def-monoidal-∞-category. -/
def nerveSimplexCategoryOp.edge {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : nerveSimplexCategoryOp.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map f.op)

open nerveSimplexCategoryOp

/-- A choice of Segal functors `C^⊗_[n] ⟶ C^⊗_[1]`, `i < n`, for `p : C^⊗ ⟶ N(Δᵒᵖ)`:
functors `proj i` with homotopies `C^⊗_[n] × Δ¹ ⟶ C^⊗` from the inclusion to `proj i`, lying
over the inert edge `ρⁱ : [n] ⟶ [1]` of `N(Δᵒᵖ)` and consisting of `p`-coCartesian edges.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12, prose), citing [L4, 1.1].
Catalogue: rt-def-monoidal-∞-category. -/
structure SegalTransport {E : SSet.{u}} (p : E ⟶ nerveSimplexCategoryOp.{u}) (n : ℕ) where
  /-- The `i`-th Segal functor `C^⊗_[n] ⟶ C^⊗_[1]`. -/
  proj : Fin n → (fiber p (vertex n) ⟶ fiber p (vertex 1))
  /-- The coCartesian transport from the inclusion of `C^⊗_[n]` to `proj i`. -/
  transport : Fin n → (fiber p (vertex n) ⊗ Δ[1] ⟶ E)
  transport_over (i : Fin n) :
    transport i ≫ p = snd _ _ ≫ yonedaEquiv.symm (edge (SimplexCategory.mkOfSucc i))
  transport_zero (i : Fin n) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transport i = pullback.fst _ _
  transport_one (i : Fin n) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transport i = proj i ≫ pullback.fst _ _
  transport_cocartesian (i : Fin n) (c : (fiber p (vertex n)) _⦋0⦌) :
    IsCocartesianEdge p (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ transport i))

/-- The map `p : C^⊗ ⟶ N(Δᵒᵖ)` exhibits a *monoidal ∞-category*: `p` is a coCartesian fibration
(an inner fibration with a `p`-coCartesian lift of every edge `[n] ⟶ [m]` from every vertex of
`C^⊗_[n]`) and for every `n ≥ 0` the Segal functor `C^⊗_[n] ⟶ (C^⊗_[1])ⁿ` is a categorical
equivalence; for `n = 0` this says `C^⊗_[0]` is contractible.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12, prose), citing [L4, 1.1].
Catalogue: rt-def-monoidal-∞-category. -/
structure IsMonoidalFibration {E : SSet.{u}} (p : E ⟶ nerveSimplexCategoryOp.{u}) : Prop where
  innerFibration : InnerFibration p
  exists_cocartesian {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : (fiber p (vertex n)) _⦋0⦌) :
    ∃ e : E _⦋1⦌, E.δ 1 e = (pullback.fst p _).app _ x ∧ p.app _ e = edge f ∧
      IsCocartesianEdge p e
  segal (n : ℕ) :
    ∃ T : SegalTransport p n, IsCategoricalEquivalence (Pi.lift T.proj)

/-- A *monoidal ∞-category*: a total space `C^⊗` with a map `C^⊗ ⟶ N(Δᵒᵖ)` that is a
coCartesian fibration satisfying the Segal condition; its fiber over `[n]` is `C^{×n}`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12, prose), citing [L4, 1.1].
Catalogue: rt-def-monoidal-∞-category. -/
structure MonoidalInfinityCategory where
  /-- The total space `C^⊗`. -/
  total : SSet.{u}
  /-- The structure map `C^⊗ ⟶ N(Δᵒᵖ)`. -/
  proj : total ⟶ nerveSimplexCategoryOp.{u}
  isMonoidalFibration : IsMonoidalFibration proj

namespace MonoidalInfinityCategory

variable (M : MonoidalInfinityCategory.{u})

/-- The underlying ∞-category `C = C^⊗_[1]` of a monoidal ∞-category.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12, prose), citing [L4, 1.1].
Catalogue: rt-def-monoidal-∞-category. -/
noncomputable abbrev underlying : SSet.{u} := fiber M.proj (vertex 1)

/-- An *algebra object* (`A∞`-algebra) of a monoidal ∞-category `p : C^⊗ ⟶ N(Δᵒᵖ)`: a section
`A` of `p` carrying every convex (inert) morphism of `Δᵒᵖ` to a `p`-coCartesian edge. Its value
at `[1]` is the underlying object; the image of `δ 1 : [1] ⟶ [2]` is the multiplication.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, §2.2, unnumbered (p. 12), citing [L4, 1.1.14].
Catalogue: rt-def-algebra-object. -/
structure AlgebraObject where
  /-- The section `N(Δᵒᵖ) ⟶ C^⊗`. -/
  sec : nerveSimplexCategoryOp.{u} ⟶ M.total
  sec_proj : sec ≫ M.proj = 𝟙 _
  map_convex {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : SimplexCategory.IsConvex f) :
    IsCocartesianEdge M.proj (sec.app _ (edge f))

end MonoidalInfinityCategory

end SSet

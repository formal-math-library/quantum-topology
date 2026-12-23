import Canon.NumberTheory.Automorphic.FunctionField.Excursion
import Mathlib.CategoryTheory.Action
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

universe u v w

noncomputable section

open CategoryTheory Polynomial

namespace MonoidHom

variable {Γ G : Type*} [Group Γ] [Group G] (ι : Γ →* G)

/-- The coset space `Y_K = G/K` of a level `K ⊆ G`, on which `Γ` acts on the left through
`ι : Γ →* G`; for the locally symmetric space, `Y_K = GL_n(F ⊗ ℝ) × GL_n(𝔸_{F,f}) / ℝ_{>0}K_∞ × K`
with `Γ = GL_n(F)` acting diagonally.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 101, prose (§V.4).
Catalogue: nt-def-stacky-convention-for-x-k-at-non-neat-level-k. -/
def LevelCover (_ι : Γ →* G) (K : Subgroup G) : Type _ := G ⧸ K

/-- `Γ` acts on `Y_K = G/K` by `γ · gK = ι(γ) g K`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 101, prose (§V.4).
Catalogue: nt-def-stacky-convention-for-x-k-at-non-neat-level-k. -/
instance (K : Subgroup G) : MulAction Γ (ι.LevelCover K) :=
  MulAction.compHom (G ⧸ K) ι

/-- For a topology on `G`, `Y_K = G/K` carries the quotient topology of `G ⧸ K`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 101, prose (§V.4).
Catalogue: nt-def-stacky-convention-for-x-k-at-non-neat-level-k. -/
instance [TopologicalSpace G] (K : Subgroup G) : TopologicalSpace (ι.LevelCover K) :=
  inferInstanceAs (TopologicalSpace (G ⧸ K))

/-- Each `γ ∈ Γ` acts on `Y_K` by a homeomorphism `gK ↦ ι(γ) gK`, so that `Γ` (discrete) acting
on the space `Y_K` presents the topological quotient stack `[Γ \ Y_K]`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 101, prose (§V.4).
Catalogue: nt-def-stacky-convention-for-x-k-at-non-neat-level-k. -/
instance [TopologicalSpace G] [SeparatelyContinuousMul G] (K : Subgroup G) :
    ContinuousConstSMul Γ (ι.LevelCover K) where
  continuous_const_smul _ := continuous_const_smul (T := G ⧸ K) (_ : G)

/-- The stacky quotient `X_K = [Γ \ G/K]`: the action groupoid of `Γ` on `G/K`. Its isomorphism
classes are the double cosets `ι(Γ) \ G / K`; the automorphisms of `gK` are the `γ` with
`ι(γ) ∈ gKg⁻¹`, trivial exactly when the level is small enough for `Γ` to act freely. At every
level, sufficiently small or not, `X_K` is this stack.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 101, prose (§V.4).
Catalogue: nt-def-stacky-convention-for-x-k-at-non-neat-level-k. -/
abbrev StackyQuotient (K : Subgroup G) : Type _ :=
  ActionCategory Γ (ι.LevelCover K)

/-- For levels `K' ≤ K`, the map of stacks `X_{K'} → X_K`: `gK' ↦ gK` on objects, `γ ↦ γ` on
morphisms. Its fibre over every object has `[K : K']` objects, so it is the covering of degree
`[K : K']` of the source's convention, also when `K` is not sufficiently small.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 101, prose (§V.4).
Catalogue: nt-def-stacky-convention-for-x-k-at-non-neat-level-k. -/
def stackyCovering {K' K : Subgroup G} (h : K' ≤ K) : ι.StackyQuotient K' ⥤ ι.StackyQuotient K where
  obj x := (show ι.LevelCover K from Subgroup.quotientMapOfLE h x.back : ActionCategory Γ _)
  map {x y} f := ⟨f.1, by
    have key : ∀ (m : Γ) (a : ι.LevelCover K'),
        m • (show ι.LevelCover K from Subgroup.quotientMapOfLE h a) =
          Subgroup.quotientMapOfLE h (m • a) := by
      intro m a
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective (show G ⧸ K' from a)
      rfl
    exact (key f.1 x.back).trans (congrArg (Subgroup.quotientMapOfLE h) f.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end MonoidHom

namespace MvPolynomial

/-- The target `R[X_1^{±1}, …, X_n^{±1}]^{S_n}` of the Satake isomorphism for `GL_n`, realised as
the symmetric polynomials in `n` variables with `e_n = X_1 ⋯ X_n` inverted.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 101, prose (§V.4).
Catalogue: nt-con-hecke-operator-9. -/
abbrev SymmetricLaurent (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  Localization (Submonoid.powers (⟨esymm (Fin n) R n, esymm_isSymmetric (Fin n) R n⟩ :
    symmetricSubalgebra (Fin n) R))

end MvPolynomial

namespace AlgEquiv

variable {n : ℕ} {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (φ : A ≃ₐ[R] MvPolynomial.SymmetricLaurent n R)

/-- The Hecke operator `T_{i,v} ∈ T_v[q_v^{1/2}]`: the element sent by the Satake isomorphism `φ`
to the `i`-th elementary symmetric polynomial `e_i(X_1, …, X_n)`. The source takes
`1 ≤ i ≤ n`; here `T_{0,v} = 1` and `T_{i,v} = 0` for `i > n`, as `e_0 = 1` and `e_i = 0`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 101, prose (§V.4).
Catalogue: nt-con-hecke-operator-9. -/
def satakeHeckeOperator (i : ℕ) : A :=
  φ.symm (algebraMap (MvPolynomial.symmetricSubalgebra (Fin n) R) _
    ⟨MvPolynomial.esymm (Fin n) R i, MvPolynomial.esymm_isSymmetric (Fin n) R i⟩)

/-- The Satake polynomial `P_v(X) = Σ_{i=0}^n (-1)^i q_v^{i(n+1)/2} T_{i,v} X^i`, for
`s = q_v^{1/2}` in the coefficient ring: constant term `T_{0,v} = 1`, degree `n`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 101, prose (§V.4).
Catalogue: nt-con-satake-polynomial. -/
def satakePolynomial (s : R) : A[X] :=
  ∑ i ∈ Finset.range (n + 1),
    C ((-1) ^ i * algebraMap R A (s ^ (i * (n + 1))) * φ.satakeHeckeOperator i) * X ^ i

end AlgEquiv

namespace CategoryTheory

attribute [local instance] FiberFunctorOver.braided

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The Tannakian `H¹`: isomorphism classes of fibre functors of `C` over `k` (exact `k`-linear
symmetric `⊗`-functors `C ⥤ FGModuleCat k`), two fibre functors being identified when there is a
monoidal natural isomorphism between them. For `C = Rep_{ℚ_p}(G)`, `G` connected reductive over
`ℚ_p`, this is `H¹(ℚ_p, G)`, the forgetful functor giving the neutral class.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §3.1, unnumbered, p. 25.
Catalogue: nt-def-tannakian-description-of-h-1-qp-g. -/
def TannakianH1 : Type _ :=
  Quot fun ω ω' : FiberFunctorOver k k C =>
    ∃ e : ω.toFunctor ≅ ω'.toFunctor, NatTrans.IsMonoidal e.hom

variable {k C} in
/-- The class `[ω] ∈ H¹` of a fibre functor `ω` of `C` over `k`; for `C = Rep_{ℚ_p}(G)` the class
of the forgetful functor is the neutral element of `H¹(ℚ_p, G)`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §3.1, unnumbered, p. 25.
Catalogue: nt-def-tannakian-description-of-h-1-qp-g. -/
def TannakianH1.mk (ω : FiberFunctorOver k k C) : TannakianH1 k C :=
  Quot.mk _ ω

end CategoryTheory

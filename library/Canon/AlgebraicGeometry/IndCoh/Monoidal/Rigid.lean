import Canon.CategoryTheory.Presentable.DGCategory.Rigid.CoMonoidal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Bimod

universe w u v v₁ u₁

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace Bimod

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] [MonoidalCategory 𝒟] [HasCoequalizers 𝒟]
  [∀ X : 𝒟, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝒟, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] monBicategory

/-- The invariants `C'' ↦ (C'')^{L⁺∇(H)_S} = Funct_A(QCoh(S), C'')` of (E.1): for an
`(A, B)`-bimodule `M` (`QCoh(S)`, with `B ≃ Funct_A(M, M)`), the right adjoint of
`C ↦ M ⊗_B C` (`Bicategory.precomp T M`), from `A`-modules to `B`-modules.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.1.1, formula (E.1).
Catalogue: rt-con-adjunction-between-qcoh-modules-qcoh-s-modules. -/
noncomputable def invariants {A B : Mon 𝒟} (M : Bimod A B) (T : Mon 𝒟)
    [(Bicategory.precomp T M).IsLeftAdjoint] : Bimod A T ⥤ Bimod B T :=
  (Bicategory.precomp T M).rightAdjoint

end Bimod

namespace AlgebraicGeometry

/-- Nothing ties the
multiplication or the filtration to `P_{G(O)}(Gr, k)`, so any commutative filtered bialgebra of
this shape is one: `k[ℕ]` with grouplike `x^n` and `B_n = k · x^n` included, whose `Spec` is the
monoid `𝔸¹`, not a group.
See more: Mirković–Vilonen, Geometric Langlands duality and representations of algebraic groups
over commutative rings, §11, equations (11.7)–(11.9).
Catalogue: rt-con-algebra-structure-b-affine-monoid-g-k-spec. -/
structure TannakianMonoidDatum (k : Type u) [CommRing k] (Λ : Type v) [AddCommMonoid Λ]
    [Preorder Λ] where
  /-- `B(k)`. -/
  B : CommBialgCat.{u} k
  /-- `B_λ(k) ⊆ B(k)`. -/
  piece : Λ → Submodule k B
  finite_piece (i : Λ) : Module.Finite k (piece i)
  free_piece (i : Λ) : Module.Free k (piece i)
  monotone_piece : Monotone piece
  iSup_piece : ⨆ i, piece i = ⊤
  comul_mem (i : Λ) {b : B} : b ∈ piece i →
    Coalgebra.comul (R := k) b ∈
      LinearMap.range (TensorProduct.map (piece i).subtype (piece i).subtype)
  one_mem : (1 : B) ∈ piece 0
  mul_le (i j : Λ) : piece i * piece j ≤ piece (i + j)

/-- It need not be a group: for `k[ℕ]` with
grouplike `x^n` it is the multiplicative monoid `𝔸¹`.
See more: Mirković–Vilonen, Geometric Langlands duality and representations of algebraic groups
over commutative rings, §11, equations (11.7)–(11.9).
Catalogue: rt-con-algebra-structure-b-affine-monoid-g-k-spec. -/
noncomputable def TannakianMonoidDatum.affineMonoid {k : Type u} [CommRing k] {Λ : Type v}
    [AddCommMonoid Λ] [Preorder Λ] (D : TannakianMonoidDatum k Λ) :
    Mon (Over (Spec (CommRingCat.of k))) :=
  (bialgSpec (CommRingCat.of k)).obj (op D.B)

end AlgebraicGeometry

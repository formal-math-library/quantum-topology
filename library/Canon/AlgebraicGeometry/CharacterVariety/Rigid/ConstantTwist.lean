import Canon.AlgebraicGeometry.CharacterVariety.Rigid
import Canon.AlgebraicGeometry.Group.FiniteFlat.Order

universe u

namespace AlgebraicGeometry.Space

open CategoryTheory

section ConstantGroupScheme

variable (k : CommRingCat.{u}) (Q : Type u) [Group Q]

/-- The constant group scheme `Q_k` of an abstract group `Q` over `Spec k`, as a group functor on
commutative `k`-algebras: `A` goes to the group of locally constant maps `Spec A → Q` under
pointwise multiplication, and `f : A → B` to pulling back along `Spec f`. It is the functor of
points `T ↦ LocallyConstant T Q` of the constant group scheme `∐_{q ∈ Q} Spec k` at the affine
`T = Spec A`. For `Q ≠ 1`, its value is `Q` only on algebras with connected spectrum.
See more: edixhoven-vdgeer-moonen-av, (3.8) Examples, item 5, printed p. 32.
Original citation: Poonen (2017), Rational points on varieties.
See more: Stacks Project, Groupoid Schemes, Example 39.5.6; Edixhoven, van der Geer, Moonen, Abelian
Varieties; Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291.
Catalogue: nt-con-constant-group-scheme. -/
noncomputable def constGroupScheme : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  (algSpec k).rightOp ⋙ GroupScheme.constantGrpFunctor (Spec k) Q

/-- The constant maps `Q → Q_k(A)`, `q ↦ (𝔭 ↦ q)`, natural in `A`: the inclusion of the constant
presheaf `A ↦ Q` into the constant group scheme.
See more: edixhoven-vdgeer-moonen-av, (3.8) Examples, item 5, printed p. 32.

Catalogue: nt-con-constant-group-scheme. -/
noncomputable def constGroupScheme.ι :
    (Functor.const (CommAlgCat.{u} k)).obj (GrpCat.of Q) ⟶ constGroupScheme k Q where
  app _ := GrpCat.ofHom LocallyConstant.constMonoidHom
  naturality _ _ _ := rfl

end ConstantGroupScheme

variable {k : CommRingCat.{u}} (Γ : Type u) [Group Γ] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {Q : Type u} [Group Q]

/-- The twisted character prestack `Loc_{G^L,or} = Loc_{G^L} ×_{Loc_Q} {w}` of a natural
`π : G^L → Q_k` into the constant group scheme of a group `Q`, and a homomorphism `w : Γ → Q`
(source: `Q = ℤ/2`, `Γ = π₁(S)`, `w` the monodromy of the orientation double cover `S̃`). It is
`TwistedCharacterStack` for `w` followed by the constant maps `Q → Q_k(k)`: objects
`(A, ρ : Γ → G^L(A), z)` with a locally constant `z : Spec A → Q` and `z⁻¹ w(γ) z = π(ρ γ)`.
See more: ben-zvi-nadler-betti, §3.1.2, unnumbered, pp. 9-10.
Catalogue: rt-def-loc-g-l-twisted-character-stack-unoriented-surface. -/
abbrev ConstTwistedCharacterStack (π : G ⟶ constGroupScheme k Q) (w : Γ →* Q) : Type _ :=
  TwistedCharacterStack Γ π (((constGroupScheme.ι k Q).app (CommAlgCat.of k k)).hom.comp w)

end AlgebraicGeometry.Space

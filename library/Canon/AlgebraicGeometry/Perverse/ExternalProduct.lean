import Canon.AlgebraicGeometry.Perverse.SixFunctor
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Monoidal.Category

universe w u v u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Action

variable {I J : Type w} (φ : J → I) (G : Type*) [Monoid G] (Loc : Type w → Type u)
  [∀ S, Category.{v} (Loc S)]

/-- The external product functor, sending a family of `Ĝ^{J_i}`-representations in local systems
on `X^{J_i}` to a `Ĝ^J`-representation in local systems on `X^J`, for `φ : J → I` with fibres
`J_i = φ⁻¹(i)`. It is built from the external product
`E = ⊠ : ∏_i Loc(X^{J_i}) ⥤ Loc(X^J)` of local systems: `(M_i, ρ_i) ↦ ⊠_i M_i`, on which
`g ∈ Ĝ^J = ∏_i Ĝ^{J_i}` acts by `⊠_i ρ_i(g|_{J_i})`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
§5.5, unnumbered item (ii) (p. 81).
Catalogue: rt-con-external-product-functor-rep. -/
def externalProduct (E : (∀ i, Loc {j // φ j = i}) ⥤ Loc J) :
    (∀ i, Action (Loc {j // φ j = i}) ({j // φ j = i} → G)) ⥤ Action (Loc J) (J → G) where
  obj M :=
    { V := E.obj fun i => (M i).V
      ρ :=
        { toFun := fun g => E.map fun i => (M i).ρ fun j => g j.1
          map_one' := by
            change E.map (fun i => (M i).ρ 1) = 𝟙 _
            simp only [map_one]
            exact E.map_id _
          map_mul' := fun g h => by
            change _ = E.map _ ≫ E.map _
            rw [← E.map_comp]
            exact congrArg E.map (funext fun i => (M i).ρ.map_mul _ _) } }
  map f :=
    { hom := E.map fun i => (f i).hom
      comm := fun g => by
        change E.map _ ≫ E.map _ = E.map _ ≫ E.map _
        rw [← E.map_comp, ← E.map_comp]
        exact congrArg E.map (funext fun i => (f i).comm _) }
  map_id M := by
    ext
    exact E.map_id _
  map_comp f g := by
    ext
    exact E.map_comp _ _

end CategoryTheory.Action

namespace CategoryTheory.Triangulated.FourFunctorFormalism

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (F : FourFunctorFormalism C D) [HasTerminal C] [MonoidalCategory (D (⊤_ C))]
  (Y : C) [HasBinaryProduct Y Y] {T : Type u₃} [Category.{v₃} T] (E : T ⥤ D (Y ⨯ Y))
  [E.IsLeftAdjoint]

/-- `(Δ_Y)_* ω_Y ∈ Shv(Y × Y)`, the direct image along the diagonal `Δ_Y : Y ⟶ Y × Y` of the
dualizing sheaf `ω_Y = γ^! 𝟙_pt` (`γ : Y ⟶ pt`, `𝟙_pt` the constant sheaf on the point): the
kernel of the identity functor of `Shv(Y)`.
See more: Arinkin et al., The stack of local systems with restricted variation, Remark 11.6.3,
(11.20)–(11.21).
Catalogue: rt-con-u-shv-value-right-adjoint-external-tensor-product. -/
noncomputable def diagonalDualizing : D (Y ⨯ Y) :=
  (F.pushforward (diag Y)).obj ((F.pullbackShriek (terminal.from Y)).obj (𝟙_ (D (⊤_ C))))

/-- `⊠^R((Δ_Y)_* ω_Y)`: the value at `(Δ_Y)_* ω_Y` of the right adjoint `⊠^R` of a left adjoint
`E = ⊠ : T ⥤ D(Y × Y)`; for arbitrary `T` and `E` that is all it is. Only when `E` is the fully
faithful external tensor product `⊠ : Shv(Y) ⊗ Shv(Y) ⥤ Shv(Y × Y)` (11.20) of AGKRRV is it
`u_{Shv(Y)}`, the unit of the Verdier self-duality of `Shv(Y)` read as a kernel, satisfying
(11.21).
See more: Arinkin et al., The stack of local systems with restricted variation, Remark 11.6.3,
(11.20)–(11.21).
Catalogue: rt-con-u-shv-value-right-adjoint-external-tensor-product. -/
noncomputable def selfDualityUnit : T :=
  E.rightAdjoint.obj (F.diagonalDualizing Y)

/-- The counit `E(⊠^R((Δ_Y)_* ω_Y)) ⟶ (Δ_Y)_* ω_Y` of `E ⊣ ⊠^R` at `(Δ_Y)_* ω_Y`; for arbitrary
`T` and `E` that is all it is. Only when `E` is the fully faithful external tensor product (11.20)
of AGKRRV is it the counit `⊠ u_{Shv(Y)} ⟶ (Δ_Y)_* ω_Y` of the Verdier self-duality unit, the
map inducing the isomorphism (11.21)
`(p₂)_*(u_{Shv(Y)} ⊗^! p₁^! F) ⟶ (p₂)_*((Δ_Y)_* ω_Y ⊗^! p₁^! F) ≃ F`.
See more: Arinkin et al., The stack of local systems with restricted variation, Remark 11.6.3,
(11.20)–(11.21).
Catalogue: rt-con-u-shv-value-right-adjoint-external-tensor-product. -/
noncomputable def selfDualityUnitToDiagonal :
    E.obj (F.selfDualityUnit Y E) ⟶ F.diagonalDualizing Y :=
  (Adjunction.ofIsLeftAdjoint E).counit.app _

end CategoryTheory.Triangulated.FourFunctorFormalism

namespace AlgebraicGeometry

variable (I : Type w) {Ĝ : Type*} [Monoid Ĝ] {Sat : Type u₁} [Category.{v₁} Sat]
  {Loc : Type u₂} [Category.{v₂} Loc] {R : Type u₃} [Category.{v₃} R] {H : Sat ⥤ Loc}
  {i : Loc ⥤ R}

/-- The lift `F_I : Sat_{X^I} ⥤ Rep(Ĝ^I, Loc(X^I))` of `H^* : Sat_{X^I} ⥤ Loc(X^I)`: for the
fully faithful generic-point restriction `i = i^*_{η_I} : Loc(X^I) ⥤ Rep(Gal(η̄_I/η_I))` and the
canonical `Ĝ^I`-action `S` on the stalks `H^*(A)_{η̄_I}` (Theorem 5.5.12), with
`e_A : S(A) ≅ i(H^*(A))` natural in `A`, `Ĝ^I` acts on `H^*(A)` by `g ↦ i⁻¹(e_A S(A)(g) e_A⁻¹)`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
§5.5, unnumbered (p. 81-82).
Catalogue: rt-con-equivariant-lift-f-i-hypercohomology-functor-h-sat-x-i. -/
noncomputable def satakeHypercohomologyLift (hi : i.FullyFaithful) (S : Sat ⥤ Action R (I → Ĝ))
    (e : ∀ A, (S.obj A).V ≅ i.obj (H.obj A))
    (he : ∀ {A B : Sat} (f : A ⟶ B), (S.map f).hom ≫ (e B).hom = (e A).hom ≫ i.map (H.map f)) :
    Sat ⥤ Action Loc (I → Ĝ) where
  obj A :=
    { V := H.obj A
      ρ := (hi.mulEquivEnd (H.obj A)).symm.toMonoidHom.comp
        ((e A).conj.toMonoidHom.comp (S.obj A).ρ) }
  map {A B} f :=
    { hom := H.map f
      comm := fun g => hi.map_injective (by
        have key : ∀ (X : Loc) (x : End (i.obj X)), i.map ((hi.mulEquivEnd X).symm x) = x :=
          fun X x => (hi.mulEquivEnd X).apply_symm_apply x
        have h₂ : i.map (H.map f) ≫ (e B).inv = (e A).inv ≫ (S.map f).hom := by
          rw [Iso.eq_inv_comp, ← reassoc_of% (he f), Iso.hom_inv_id, Category.comp_id]
        change i.map ((hi.mulEquivEnd (H.obj A)).symm ((e A).conj ((S.obj A).ρ g)) ≫ H.map f) =
          i.map (H.map f ≫ (hi.mulEquivEnd (H.obj B)).symm ((e B).conj ((S.obj B).ρ g)))
        rw [i.map_comp, i.map_comp, key, key, Iso.conj_apply, Iso.conj_apply]
        simp only [Category.assoc]
        rw [← he f, reassoc_of% (S.map f).comm g, ← reassoc_of% h₂]) }
  map_id A := by
    ext
    exact H.map_id A
  map_comp f g := by
    ext
    exact H.map_comp f g

end AlgebraicGeometry

import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Data.Nat.Prime.Defs

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]

/-- A spectrum `X` is *`p`-local* if every homotopy group `π_k X = [𝟙⟦k⟧, X]`, `k ∈ ℤ`, is a
`p`-local abelian group (a module over `ℤ_(p)`): multiplication by every `n` prime to `p` is a
bijection of `π_k X`.
See more: Barthel et al., Chromatic structures in stable homotopy theory, §2.1, unnumbered, prose.
Catalogue: ht-def-p-local-spectrum. -/
def isPLocal (p : ℕ) [Fact p.Prime] : ObjectProperty C :=
  fun X => ∀ (k : ℤ) (n : ℕ), n.Coprime p →
    Function.Bijective fun a : (𝟙_ C)⟦k⟧ ⟶ X => n • a

variable (C) in
/-- `Sp_(p)`, the category of `p`-local spectra: the full subcategory of `Sp` spanned by the
spectra whose homotopy groups are `p`-local.
See more: Barthel et al., Chromatic structures in stable homotopy theory, §2.1, unnumbered, prose.
Catalogue: ht-def-p-local-spectrum. -/
abbrev PLocalSpectra (p : ℕ) [Fact p.Prime] : Type _ := (isPLocal (C := C) p).FullSubcategory

variable (C) in
/-- The *standing convention* (Convention 2.4): a prime `p` is fixed and every spectrum is
`p`-local, so that `Sp` stands for `Sp_(p)`; stated as a property of the category `C` standing
for `Ho(Sp)`: all of its objects are `p`-local.
See more: Barthel et al., Chromatic structures in stable homotopy theory, Convention 2.4.
Catalogue: ht-not-standing-convention-fixed-prime-and-p-localization-of-all-sp. -/
class PLocalConvention (p : ℕ) [Fact p.Prime] : Prop where
  /-- Every spectrum is `p`-local. -/
  pLocal (X : C) : isPLocal p X

end CategoryTheory.Pretriangulated

namespace SSet

/-- The *pointwise tensor product* `L ⊗ M` of two `C`-valued local systems on `X`, for a tensor
product functor `t : C × C ⟶ C`: the local system `x ↦ L_x ⊗ M_x`, i.e. `(L, M) : X ⟶ C × C`
followed by `t`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §5.4, unnumbered
(introductory paragraph before Theorem 5.4.3).
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
abbrev LocalSystem.tensor {X : SSet.{u}} [KanComplex X] {C : QCat.{u}}
    (t : C.obj ⊗ C.obj ⟶ C.obj) (L M : LocalSystem X C) : LocalSystem X C :=
  lift L M ≫ t

/-- The *pointwise tensor product* of `C`-valued local systems on `X`: for a tensor product
functor `t : C × C ⟶ C` (for Hopkins–Lurie, the `K(n)`-localized smash product on
`C = Sp_{K(n)}`), the functor `Fun(X, C) × Fun(X, C) ⟶ Fun(X, C)`, `(L, M) ↦ (x ↦ L_x ⊗ M_x)`,
curried from `X × Fun(X, C) × Fun(X, C) ⟶ C × C ⟶ C`, `(x, L, M) ↦ t(L_x, M_x)`. When `C` is
the underlying ∞-category of a symmetric monoidal `p : C^⊗ ⟶ N(Fin∗)` and `t = T.tensor` for
`T : SSet.TensorFunctor p`, it is the underlying tensor functor of the pointwise symmetric
monoidal structure `localSystemsMonoidal p X` on `Fun(X, C)`, with unit `δ(𝟙)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §5.4, unnumbered
(introductory paragraph before Theorem 5.4.3).
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
noncomputable def localSystemTensor (X : SSet.{u}) (C : QCat.{u}) (t : C.obj ⊗ C.obj ⟶ C.obj) :
    (localSystems X C).obj ⊗ (localSystems X C).obj ⟶ (localSystems X C).obj :=
  curry (lift (X ◁ fst _ _ ≫ (ihom.ev X).app C.obj) (X ◁ snd _ _ ≫ (ihom.ev X).app C.obj) ≫ t)

/-- `Fun(X, C)^⊗`, the *pointwise symmetric monoidal structure* on `Fun(X, C)` for
`p : C^⊗ ⟶ N(Fin∗)`: the pointwise structure `Fun(X, C^⊗) ×_{Fun(X, N(Fin∗))} N(Fin∗) ⟶ N(Fin∗)`
(`SSet.pointwiseFunctorOperad`), whose fibre over `⟨1⟩` is `Fun(X, C)`; symmetric monoidal when
`p` is (`SSet.IsSymmetricMonoidalInfinityCategory p`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §5.4, unnumbered
(introductory paragraph before Theorem 5.4.3).
See more: Lurie, Higher Algebra, Remark 2.1.3.4.
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
noncomputable abbrev localSystemsMonoidal {C : SSet.{u}} (p : C ⟶ finPointedNerve.{u})
    (X : SSet.{u}) : Over finPointedNerve.{u} :=
  pointwiseFunctorOperad p X

/-- `(f^*)^⊗ : Fun(Y, C)^⊗ ⟶ Fun(X, C)^⊗`, the symmetric monoidal pullback along `f : X ⟶ Y`:
the map over `N(Fin∗)` induced by `f^* = pre f` on `Fun(Y, C^⊗) ⟶ Fun(X, C^⊗)` and on
`Fun(Y, N(Fin∗)) ⟶ Fun(X, N(Fin∗))`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §5.4, unnumbered
(introductory paragraph before Theorem 5.4.3).
Catalogue: ht-con-pointwise-symmetric-monoidal-structure-on-local-systems-of-k. -/
noncomputable def localSystemPullbackMonoidal {C : SSet.{u}} (p : C ⟶ finPointedNerve.{u})
    {X Y : SSet.{u}} (f : X ⟶ Y) : localSystemsMonoidal p Y ⟶ localSystemsMonoidal p X :=
  Over.homMk (pullback.map _ _ _ _ ((pre f).app C) (𝟙 _) ((pre f).app finPointedNerve.{u})
    (pre_comm_ihom_map f p).symm (by rw [curry_pre_app, whiskerRight_snd, Category.id_comp]))
    (by
      change _ ≫ pullback.snd _ _ = pullback.snd _ _
      rw [pullback.lift_snd, Category.comp_id])

end SSet

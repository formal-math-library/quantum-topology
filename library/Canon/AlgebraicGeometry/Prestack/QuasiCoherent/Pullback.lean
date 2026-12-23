import Canon.AlgebraicGeometry.Prestack.QuasiCoherent
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
import Mathlib.AlgebraicGeometry.Modules.Sheaf

universe w u

open CategoryTheory Opposite

noncomputable section

/-- The functor `A ↦ A-mod` from associative `k`-algebras: the pseudofunctor
`(AssocAlg_k)ᵒᵖ → Cat` sending `A` to its category of (left) modules, and `f : A → B` to the
restriction of scalars `B-mod → A-mod`. It is Mathlib's functor on rings, restricted along the
forgetful functor `AssocAlg_k → Ring`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §1.1, unnumbered.
Catalogue: ht-con-the-functor-a-a-mod. -/
def AlgCat.moduleCatRestrictScalarsPseudofunctor (k : Type u) [CommRing k] :
    Pseudofunctor (LocallyDiscrete (AlgCat.{u} k)ᵒᵖ) Cat.{u, u + 1} :=
  (forget₂ (AlgCat.{u} k) RingCat.{u}).op.toPseudofunctor.comp
    RingCat.moduleCatRestrictScalarsPseudofunctor.{u, u}

namespace AlgebraicGeometry

/-- `QCoh_{Sch^aff} : Sch^aff → Cat`, `S ↦ QCoh(S) = Γ(S, O_S)-mod`, covariant through the
direct image `f_*`: restriction of scalars along `Γ(S') → Γ(S)` for `f : S → S'`. It is the
composite of `Γ`, the forgetful functor from commutative to associative rings, and `A ↦ A-mod`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §1.1.1-1.1.2,
(1.1)-(1.2).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §1.1.1-1.1.2,
equations (1.1)-(1.2).
Catalogue: ht-con-quasi-coherent-sheaves-on-an-affine-scheme. -/
def AffineScheme.moduleCatPushforwardPseudofunctor :
    Pseudofunctor (LocallyDiscrete AffineScheme.{u}) Cat.{u, u + 1} :=
  (AffineScheme.Γ.rightOp ⋙ (forget₂ CommRingCat.{u} RingCat.{u}).op).toPseudofunctor.comp
    RingCat.moduleCatRestrictScalarsPseudofunctor.{u, u}

/-- An object `z : S → Z` of `(Sch^aff)_{/Z}` (an affine scheme `S` over a scheme `Z`) is an
open affine chart of `Z` when `z` is an open embedding.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §1.4.3, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §1.4.3.
Catalogue: ht-con-the-category-of-open-affine-subschemes-of-a-scheme. -/
def Scheme.IsAffineOpenEmbedding (Z : Scheme.{u}) :
    ObjectProperty (CostructuredArrow AffineScheme.forgetToScheme Z) :=
  fun x => IsOpenImmersion x.hom

/-- `(Sch^aff)_{Z,open}`: the full subcategory of `(Sch^aff)_{/Z}` on the open embeddings
`z : S → Z` with `S` affine. Its morphisms are automatically open embeddings.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §1.4.3, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §1.4.3.
Catalogue: ht-con-the-category-of-open-affine-subschemes-of-a-scheme. -/
abbrev Scheme.AffineOpenEmbeddings (Z : Scheme.{u}) : Type (u + 1) :=
  (Scheme.IsAffineOpenEmbedding Z).FullSubcategory

/-- `A = f_* O_X` for a morphism of schemes `f : X → Y`: the direct image of the structure
sheaf, a sheaf of rings on `Y`, with `Γ(U, f_* O_X) = Γ(f⁻¹ U, O_X)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.2.5,
equation (3.6).
Catalogue: ht-con-comparison-functor-from-qcoh-y-to-a-modules-in-qcoh-y. -/
abbrev Scheme.Hom.directImageRing {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  ((TopologicalSpace.Opens.map f.base).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj X.ringCatSheaf

/-- The comparison functor (3.6), `QCoh(X) → A-mod(QCoh(Y))` with `A = f_* O_X`: the direct
image `f_* M` with its `f_* O_X`-module structure. It factors `f_*`: restricting scalars along
`O_Y → f_* O_X` gives back `f_* M`. Not an equivalence in general.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.2.5,
equation (3.6).
Catalogue: ht-con-comparison-functor-from-qcoh-y-to-a-modules-in-qcoh-y. -/
def Scheme.Modules.pushforwardAsModule {X Y : Scheme.{u}} (f : X ⟶ Y) :
    X.Modules ⥤ SheafOfModules.{u} f.directImageRing :=
  SheafOfModules.pushforward (𝟙 _)

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)

/-- The functor `QCoh*` on set-valued prestacks over affine schemes: `Y` goes to the limit
`QCoh(Y)` of the `QCoh(S)` over the affine schemes `S → Y`, and a map `f : Y' ⟶ Y` to the pullback
`f^*`, whose component at `y' : S → Y'` is the component at `f ∘ y'`.  The affine input `Q` sends
`S` to the derived ∞-category of `Γ(S, O)`-modules and a map to derived base change, by the
conditions of `AffineQCoh`.

See more: gaitsgory-rozenblyum-vol1 p.181
See more: gaitsgory-rozenblyum-vol1 p.182
Convention: prestacks are set-valued on classical affine schemes, which suffice for classical prestacks (Lemma 1.2.2, p.182), and the values are the underlying ∞-categories as simplicial sets; the linear structure over the coefficients is not recorded on them. -/
def qcohFunctor : (AffineScheme.{u}ᵒᵖ ⥤ Type u)ᵒᵖ ⥤ SSet.{u + 1} where
  obj Y := Q.qcoh Y.unop
  map f := Q.pullbackPrestack f.unop
  map_id _ := by
    ext n : 3
    funext α
    exact Subtype.ext (NatTrans.ext (funext fun _ => rfl))
  map_comp _ _ := by
    ext n : 3
    funext α
    exact Subtype.ext (NatTrans.ext (funext fun _ => rfl))

end AffineQCoh

end AlgebraicGeometry

end

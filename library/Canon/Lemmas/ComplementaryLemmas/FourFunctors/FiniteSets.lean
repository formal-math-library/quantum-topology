import Canon.AlgebraicGeometry.Perverse.SixFunctor
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.FibreSums
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.VectorSpaces
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The formalism of four functors on finite sets

For a pretriangulated category `T` the sheaves with values in `T` on a finite discrete space `I`
are the families of objects of `T` indexed by `I`. For a map `f : I → J` of finite sets the
inverse images `f^* = f^!` are the pull-backs of families, and the direct images `f_* = f_!` are
the sums over the fibres of `f`. The direct image of the constant family of lines counts the points
of the fibres.
-/

open CategoryTheory Limits MonoidalCategory Pretriangulated Triangulated

noncomputable section

namespace ComplementaryLemmas.FiniteSets

universe v u

/-- The formalism of four functors on finite sets with values in a pretriangulated category:
`f^* = f^!` is the pull-back of families, `f_* = f_!` the sum over the fibres. -/
def formalism (T : Type u) [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] :
    FourFunctorFormalism FintypeCat.{0} (fun I => Family T I.obj) where
  pushforward f := sum T f
  pushforwardProper f := sum T f
  pullback f := pull T f
  pullbackShriek f := pull T f
  adjPullback f := pullAdj f
  adjShriek f := sumAdj f
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := Iso.refl _
  pullbackShriekId _ := Iso.refl _
  pullbackShriekComp _ _ := Iso.refl _
  pullback_assoc f g h := by
    ext L i
    rw [CategoryTheory.eqToHom_app, Family.app_eqToHom]
    exact five_ids (L.obj (h (g (f i))))
  pullback_id_comp f := by
    ext L i
    rw [CategoryTheory.eqToHom_app, Family.app_eqToHom]
    exact three_ids (L.obj (f i))
  pullback_comp_id f := by
    ext L i
    rw [CategoryTheory.eqToHom_app, Family.app_eqToHom]
    exact three_ids (L.obj (f i))
  pullbackShriek_assoc f g h := by
    ext L i
    rw [CategoryTheory.eqToHom_app, Family.app_eqToHom]
    exact five_ids (L.obj (h (g (f i))))
  pullbackShriek_id_comp f := by
    ext L i
    rw [CategoryTheory.eqToHom_app, Family.app_eqToHom]
    exact three_ids (L.obj (f i))
  pullbackShriek_comp_id f := by
    ext L i
    rw [CategoryTheory.eqToHom_app, Family.app_eqToHom]
    exact three_ids (L.obj (f i))
  forgetSupports f := 𝟙 _
  forgetSupports_id I := by
    ext K j
    rw [NatTrans.comp_app, conjugateIsoEquiv_symm_apply_hom, conjugateIsoEquiv_apply_inv,
      conjugateEquiv_symm_apply_app, conjugateEquiv_apply_app]
    exact codiagonal_diagonal_id K.obj j
  forgetSupports_comp f g := by
    ext K j
    rw [NatTrans.comp_app, NatTrans.comp_app, conjugateIsoEquiv_symm_apply_hom,
      conjugateIsoEquiv_apply_inv, conjugateEquiv_symm_apply_app, conjugateEquiv_apply_app,
      Adjunction.comp_unit_app, Adjunction.comp_counit_app]
    exact codiagonal_diagonal_comp f g K.obj j

/-- The dimension of a vector space. -/
def dim (V : Vec) : ℕ :=
  let W : ModuleCat.{0} ℚ := V
  Module.finrank ℚ W

/-- The direct image `q_!` of the constant family of lines has at `b` the dimension of the number of
points of the fibre of `q` over `b`. -/
theorem dim_pushforwardProper_unit {X Y P : FintypeCat.{0}} (q : X ⟶ Y) (p : X ⟶ P) (b : Y) :
    dim ((((formalism Vec).pushforwardProper q).obj
      (((formalism Vec).pullback p).obj (𝟙_ (Family Vec P.obj)))).obj b) =
        Nat.card {x // q x = b} := by
  have := Fintype.ofFinite {x // q x = b}
  have e := (ModuleCat.biproductIsoPi fun _ : {x // q x = b} => 𝟙_ (ModuleCat.{0} ℚ)).toLinearEquiv
  rw [Nat.card_eq_fintype_card]
  exact e.finrank_eq.trans (Module.finrank_pi ℚ)

end ComplementaryLemmas.FiniteSets

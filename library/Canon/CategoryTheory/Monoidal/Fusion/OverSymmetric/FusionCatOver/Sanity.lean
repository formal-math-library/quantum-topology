import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric.FusionCatOver
import Canon.CategoryTheory.Monoidal.Fusion.SVec.Bundled
import Canon.Models.SVecRepZ2

noncomputable section

namespace FusionOverSanity

open CategoryTheory MonoidalCategory PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

universe w v u v₁ u₁

/-- `sVec` as a fusion category over itself, through `X ↦ (X, c̃(X, -))`. The carrier is `E`
itself (the unit member `A = E`; degenerate as an inhabitant); its clauses are in earnest: `E` has
the fermion `f` with `c_{f,f} = -1`, and `T` is full and faithful on it.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27; `ι_0`, pdf p. 3.
Catalogue: qt-def-super-witt-group. -/
def sVecOverItself : FusionCatOver ℂ SVecFD := FusionCatOver.self ℂ SVecFD

/-- The inverse self-braiding of the fermion of `sVec` is `-1`.
See more: Lan, Kong, Wen, Modular extensions, sVec with its `Z_2`-graded braiding, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem braiding_odd_inv : (β_ SVecFD.odd SVecFD.odd).inv = -𝟙 (SVecFD.odd ⊗ SVecFD.odd) :=
  Iso.inv_ext (by
    rw [SVecFD.braiding_odd, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp,
      neg_neg])

/-- In `Z(sVec)`, the half-braiding of `T(f)` at `f` is `-1` (the reversed braiding
`c_{f,f}⁻¹ = -1` of `sVec`), so `T(f)` is not `f` with a trivial half-braiding.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27; `ι_0`, pdf p. 3.
Catalogue: qt-def-super-witt-group. -/
theorem sVecOverItself_halfBraiding_odd :
    ((sVecOverItself.T.toFunctor.obj SVecFD.odd).2.β SVecFD.odd).hom =
      -𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  change (β_ SVecFD.odd SVecFD.odd).inv = _
  exact braiding_odd_inv

section General

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
  [Abelian E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [RigidCategory E] [IsFusionCategory k E] [SymmetricCategory E]

/-- A full embedding reflects isomorphisms: if `T X ≅ T Y` in `Z(A)`, then `X ≅ Y` in `E`.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem nonempty_iso_of_T (A : FusionCatOver.{w, v, u, v₁, u₁} k E) {X Y : E}
    (e : A.T.toFunctor.obj X ≅ A.T.toFunctor.obj Y) : Nonempty (X ≅ Y) :=
  ⟨A.T.toFunctor.preimageIso e⟩

/-- For a symmetric `E`, the convention on `Z(A)` is immaterial: `T`, braided for the braiding
of DGNO on `Z(A)` (`reverseBraiding (Center A)`), with the same tensor structure also satisfies
the braiding equation for Mathlib's default braiding on `Center A`. The same statement and proof
as `FusionCatOver.T_braided_default` of CenterOver.lean, which this file does not import: here
it checks that the claim of the header of FusionCatOver.lean holds over that file alone.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem T_braided_default (A : FusionCatOver.{w, v, u, v₁, u₁} k E) (X Y : E) :
    letI : A.T.toFunctor.Monoidal := A.T.braided.toMonoidal
    Functor.LaxMonoidal.μ A.T.toFunctor X Y ≫ A.T.toFunctor.map (β_ X Y).hom =
      (β_ (A.T.toFunctor.obj X) (A.T.toFunctor.obj Y)).hom ≫
        Functor.LaxMonoidal.μ A.T.toFunctor Y X := by
  let _ : A.T.toFunctor.Monoidal := A.T.braided.toMonoidal
  have h : Functor.LaxMonoidal.μ A.T.toFunctor Y X ≫ A.T.toFunctor.map (β_ Y X).hom =
      (β_ (A.T.toFunctor.obj X) (A.T.toFunctor.obj Y)).inv ≫
        Functor.LaxMonoidal.μ A.T.toFunctor X Y := by
    let _ : BraidedCategory (Center A.carrier) := reverseBraiding _
    let _ := A.T.braided
    exact Functor.LaxBraided.braided Y X
  rw [← Iso.inv_ext (SymmetricCategory.symmetry X Y)] at h
  have h2 := congrArg (fun g => (β_ (A.T.toFunctor.obj X) (A.T.toFunctor.obj Y)).hom ≫ g ≫
    A.T.toFunctor.map (β_ X Y).hom) h
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Iso.hom_inv_id_assoc] at h2
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h2
  exact h2.symm

end General

/-- In `Z(sVec)`, `T(f)` is not isomorphic to `T(𝟙)`: fullness and faithfulness at work (a
braided functor `E ⥤ Z(A)` that is not faithful may send `f` and `𝟙` to isomorphic objects).
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem sVecOverItself_odd_not_iso_unit :
    IsEmpty (sVecOverItself.T.toFunctor.obj SVecFD.odd ≅
      sVecOverItself.T.toFunctor.obj (𝟙_ SVecFD)) :=
  ⟨fun e => (SVecFD.odd_not_iso_unit).false (nonempty_iso_of_T sVecOverItself e).some⟩

/-- At `sVec` over itself the composite `E → Z(A) → A` is additive and `ℂ`-linear (it is the
identity on morphisms): the condition under which CenterOverLinear.lean makes `Z_{/E}(A)` a braided
category over `E` holds at this member, though Definition 5.10 does not ask it.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem sVecOverItself_composite_additive_linear :
    ∃ _ : (sVecOverItself.T.toFunctor ⋙ Center.forget SVecFD).Additive,
      (sVecOverItself.T.toFunctor ⋙ Center.forget SVecFD).Linear ℂ :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩

attribute [local instance] Abelian.hasFiniteBiproducts

/-- `sVec ⊠ Rep(ℤ/2)` as a fusion category over `sVec`: the carrier is `Vec_{ℤ/2 × ℤ/2}` with the
super sign on the first coordinate, not `sVec`; `T` is `sVec ↪ sVec ⊠ Rep(ℤ/2)`, `a ↦ (a, 0)`,
followed by `X ↦ (X, c̃(X, -))` (DGNO's Remark 4.17, the library's
`BraidedCategoryOver.toFusionCategoryOverSymmetric`); `T` is full and faithful.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
def sVecRepOver : FusionCatOver ℂ SVecFD where
  carrier := SVecRepZ2.Cat
  T := SVecRepZ2.central.toCentralFunctor
  full := SVecRepZ2.central_full
  faithful := SVecRepZ2.central_faithful

/-- The carrier of `sVecRepOver` is not `sVec`, nor is `T` onto: the simple object of degree
`(0, 1)` is isomorphic to no underlying object `T(X)`, which all live in degrees `(a, 0)`. A
reading of Definition 5.10 by which the only fusion category over `E` is `E` fails here.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem sVecRepOver_not_iso_T (X : SVecFD) :
    IsEmpty (@Iso SVecRepZ2.Cat _ (sVecRepOver.T.toFunctor.obj X).1
      (GMat.simpleObj SVecRepZ2.sign (0, 1))) := by
  change IsEmpty (SVecRepZ2.incl.obj X ≅ GMat.simpleObj SVecRepZ2.sign (0, 1))
  exact ⟨fun e => GMat.one_ne_zero_end (σ := SVecRepZ2.sign) (0, 1) (by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h0 : e.inv = 0 := Subtype.ext (HMat.hom_ext fun a b =>
      (GMat.hom_zero e.inv (a := a) (b := b) fun h => h10 (congrArg Prod.snd h)).trans rfl)
    rw [← e.inv_hom_id, h0, Limits.zero_comp])⟩

/-- In `Z(sVec ⊠ Rep(ℤ/2))`, `T(f) ≇ T(𝟙)`: the full embedding of `sVecRepOver` reflects
isomorphisms.
See more: Lan, Kong, Wen, Modular extensions, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem sVecRepOver_odd_not_iso_unit :
    IsEmpty (sVecRepOver.T.toFunctor.obj SVecFD.odd ≅ sVecRepOver.T.toFunctor.obj (𝟙_ SVecFD)) :=
  ⟨fun e => (SVecFD.odd_not_iso_unit).false (nonempty_iso_of_T sVecRepOver e).some⟩

end FusionOverSanity

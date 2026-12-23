import Canon.AlgebraicGeometry.IndScheme.LoopSpace
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace LoopSpaceWidening.PModuleProbe

/-- The functor of points of a scheme on affine test schemes, `X ↦ (S ↦ Hom(S, X))`.

See more: beilinson-drinfeld-hitchin, §7.11.3, Remark (i).
Catalogue: rt-def-dp-module-ind-scheme. -/
abbrev pointsOnAffines : Scheme.{0} ⥤ AffineScheme.{0}ᵒᵖ ⥤ Type :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj AffineScheme.forgetToScheme.op

/-- At the empty affine scheme a filtered colimit `Y = colim_i X_i` of schemes, taken in
prestacks, has at most one point: evaluation at `∅` gives a filtered colimit of the sets
`Hom(∅, X_i)`, each with one element. Every ind-scheme is such a colimit (not proved here).

See more: beilinson-drinfeld-hitchin, §7.11.3, Remark (i).
Catalogue: rt-def-dp-module-ind-scheme. -/
theorem subsingleton_empty_of_isColimit {Y : AffineScheme.{0}ᵒᵖ ⥤ Type} {I : Type}
    [SmallCategory I] [IsFiltered I] (X : I ⥤ Scheme.{0})
    (ι : X ⋙ pointsOnAffines ⟶ (Functor.const I).obj Y) (hY : IsColimit (Cocone.mk Y ι)) :
    Subsingleton (Y.obj (op (AffineScheme.of (∅ : Scheme.{0})))) := by
  let E := (evaluation AffineScheme.{0}ᵒᵖ Type).obj (op (AffineScheme.of (∅ : Scheme.{0})))
  have hc : IsColimit (E.mapCocone (Cocone.mk Y ι)) := isColimitOfPreserves E hY
  refine ⟨fun a b => ?_⟩
  obtain ⟨j, a', b', rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ hc a b
  have e : a' = b' := emptyIsInitial.hom_ext (a' : (∅ : Scheme.{0}) ⟶ _) b'
  rw [e]

/-- The constant prestack `ℕ`, `S ↦ ℕ`: a copy of the point for each `n`, also over `∅`.

See more: beilinson-drinfeld-hitchin, §7.11.3, Remark (i).
Catalogue: rt-def-dp-module-ind-scheme. -/
abbrev natPrestack : AffineScheme.{0}ᵒᵖ ⥤ Type :=
  (Functor.const AffineScheme.{0}ᵒᵖ).obj ℕ

/-- The constant fibred category of types, `S ↦ Type`, with identity pullbacks (strict).

See more: beilinson-drinfeld-hitchin, §7.11.3, Remark (i).
Catalogue: rt-def-dp-module-ind-scheme. -/
abbrev typesFibred : AffineScheme.{0}ᵒᵖ ⥤ Cat.{0, 1} :=
  (Functor.const AffineScheme.{0}ᵒᵖ).obj (Cat.of Type)

/-- Fact (1), `PModule` at the instance: on the constant prestack `ℕ`, the `F^p`-object with fibre
`Fin n` over the point `n`, with identity transitions. Its fibres depend on the point.
See more: beilinson-drinfeld-hitchin, §7.11.3, Remark (i).
Catalogue: rt-def-dp-module-ind-scheme. -/
def finFamily : PModule typesFibred natPrestack where
  obj _ n := (Fin n : Type)
  iso _ _ := Iso.refl _
  cocycle _ _ _ := rfl

/-- Fact (1), `PModule.Hom` at the instance: reversal `i ↦ n - 1 - i` of each fibre `Fin n`.
See more: beilinson-drinfeld-hitchin, §7.11.3, Remark (i).
Catalogue: rt-def-dp-module-ind-scheme. -/
def finRev : PModule.Hom finFamily finFamily where
  app _ n := TypeCat.ofHom (Fin.rev : Fin n → Fin n)
  comm _ _ := rfl

/-- Fact (1), the category `PModule.instCategory` at the instance: reversal is not the identity
of `finFamily` (on the fibre `Fin 2` it swaps `0` and `1`).
See more: beilinson-drinfeld-hitchin, §7.11.3, Remark (i).
Catalogue: rt-def-dp-module-ind-scheme. -/
theorem finRev_ne_id : (finRev : finFamily ⟶ finFamily) ≠ 𝟙 finFamily := by
  intro h
  have h1 : (TypeCat.ofHom (Fin.rev : Fin 2 → Fin 2) : Fin 2 ⟶ Fin 2) = 𝟙 (Fin 2) :=
    congrArg (fun a : finFamily ⟶ finFamily =>
      (show PModule.Hom finFamily finFamily from a).app (AffineScheme.of (∅ : Scheme.{0}))
        (show natPrestack.obj (op (AffineScheme.of (∅ : Scheme.{0}))) from (2 : ℕ))) h
  have h2 := ConcreteCategory.congr_hom h1 (0 : Fin 2)
  simp at h2

/-- Fact (2), the dropped assumption fails at the instance: the constant prestack `ℕ` is no
filtered colimit of schemes in prestacks (along any transitions), so in particular (not proved here) not an
ind-scheme, since it has the two distinct points `0` and `1` over the empty affine scheme.
See more: beilinson-drinfeld-hitchin, §7.11.3, Remark (i).
Catalogue: rt-def-dp-module-ind-scheme. -/
theorem natPrestack_not_isColimit {I : Type} [SmallCategory I] [IsFiltered I]
    (X : I ⥤ Scheme.{0}) (ι : X ⋙ pointsOnAffines ⟶ (Functor.const I).obj natPrestack) :
    IsEmpty (IsColimit (Cocone.mk natPrestack ι)) := by
  refine ⟨fun hY => ?_⟩
  have hs := subsingleton_empty_of_isColimit X ι hY
  have h01 : (0 : ℕ) = 1 := @Subsingleton.elim _ hs (0 : ℕ) (1 : ℕ)
  exact absurd h01 (by decide)

end LoopSpaceWidening.PModuleProbe

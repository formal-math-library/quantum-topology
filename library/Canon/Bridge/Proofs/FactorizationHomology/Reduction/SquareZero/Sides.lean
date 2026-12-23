/-
The two summands of a square-zero extension as reflective parts.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Retract
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Basic

/-!
# The sides of a square-zero extension

The category of pairs has the summand `A` on the side `false` and the summand `M` on the side
`true`; both are reflective, and a pair lies on a side when its other part is zero.

* `SquareZero.sides`: the two reflective parts.
* `SquareZero.isIso_unit_false`, `isIso_unit_true`: the pairs on the two sides.
-/

open CategoryTheory Limits ZeroObject

noncomputable section

namespace FactorizationHomology.Bridge.SquareZero

universe w

variable {k : Type w} [CommRing k] (A M : Pr.{w, w, w+1} k)

/-- The categories of the two sides. -/
abbrev sideValue (b : Bool) : Pr.{w, w, w+1} k :=
  bif b then M else A

/-- The projection to `A` is left adjoint to the inclusion. -/
def fstAdjunction : fstFunctor A M ⊣ inlFunctor A M where
  unit :=
    { app := fun X => ⟨𝟙 X.fst, 0⟩
      naturality := fun _ _ f => hom_ext ((Category.comp_id f.fst).trans (Category.id_comp _).symm)
        ((isZero_zero M.carrier).eq_of_tgt _ _) }
  counit :=
    { app := fun a => 𝟙 a
      naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm }
  left_triangle_components _ := Category.comp_id _
  right_triangle_components _ :=
    hom_ext (Category.comp_id _) ((isZero_zero M.carrier).eq_of_tgt _ _)

/-- The projection to `M` is left adjoint to the inclusion. -/
def sndAdjunction : sndFunctor A M ⊣ inrFunctor A M where
  unit :=
    { app := fun X => ⟨0, 𝟙 X.snd⟩
      naturality := fun _ _ f => hom_ext ((isZero_zero A.carrier).eq_of_tgt _ _)
        ((Category.comp_id f.snd).trans (Category.id_comp _).symm) }
  counit :=
    { app := fun m => 𝟙 m
      naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm }
  left_triangle_components _ := Category.comp_id _
  right_triangle_components _ :=
    hom_ext ((isZero_zero A.carrier).eq_of_tgt _ _) (Category.comp_id _)

/-- The two summands. -/
def sides : Parts (pr A M) (sideValue A M) where
  proj
    | false => fstFunctor A M
    | true => sndFunctor A M
  incl
    | false => inlFunctor A M
    | true => inrFunctor A M
  isCocontinuousLinear_proj
    | false => ⟨inferInstanceAs (fstFunctor A M).Additive,
        inferInstanceAs ((fstFunctor A M).Linear k),
        inferInstanceAs (PreservesColimitsOfSize.{w, w} (fstFunctor A M))⟩
    | true => ⟨inferInstanceAs (sndFunctor A M).Additive,
        inferInstanceAs ((sndFunctor A M).Linear k),
        inferInstanceAs (PreservesColimitsOfSize.{w, w} (sndFunctor A M))⟩
  isCocontinuousLinear_incl
    | false => ⟨inferInstanceAs (inlFunctor A M).Additive,
        inferInstanceAs ((inlFunctor A M).Linear k),
        inferInstanceAs (PreservesColimitsOfSize.{w, w} (inlFunctor A M))⟩
    | true => ⟨inferInstanceAs (inrFunctor A M).Additive,
        inferInstanceAs ((inrFunctor A M).Linear k),
        inferInstanceAs (PreservesColimitsOfSize.{w, w} (inrFunctor A M))⟩
  adj
    | false => fstAdjunction A M
    | true => sndAdjunction A M
  isIso_counit
    | false => ⟨⟨
      { app := fun a => 𝟙 a
        naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm },
      NatTrans.ext (funext fun _ => Category.id_comp _),
        NatTrans.ext (funext fun _ => Category.id_comp _)⟩⟩
    | true => ⟨⟨
      { app := fun a => 𝟙 a
        naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm },
      NatTrans.ext (funext fun _ => Category.id_comp _),
        NatTrans.ext (funext fun _ => Category.id_comp _)⟩⟩

variable {A M}

/-- A pair with no part in `M` is on the side of `A`. -/
theorem isIso_unit_false (X : SquareZero A M) (h : IsZero X.snd) :
    IsIso (((sides A M).adj false).unit.app X) :=
  ⟨⟨(⟨𝟙 X.fst, 0⟩ : (inlFunctor A M).obj X.fst ⟶ X),
    hom_ext (Category.comp_id _) (h.eq_of_src _ _),
    hom_ext (Category.comp_id _) ((isZero_zero M.carrier).eq_of_src _ _)⟩⟩

/-- A pair with no part in `A` is on the side of `M`. -/
theorem isIso_unit_true (X : SquareZero A M) (h : IsZero X.fst) :
    IsIso (((sides A M).adj true).unit.app X) :=
  ⟨⟨(⟨0, 𝟙 X.snd⟩ : (inrFunctor A M).obj X.snd ⟶ X),
    hom_ext (h.eq_of_src _ _) (Category.comp_id _),
    hom_ext ((isZero_zero A.carrier).eq_of_src _ _) (Category.comp_id _)⟩⟩

end FactorizationHomology.Bridge.SquareZero

end

import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
import Mathlib.CategoryTheory.Sites.InducedTopology
import Mathlib.CategoryTheory.Sites.Pullback

universe v u v' u'

open CategoryTheory

namespace AlgebraicGeometry.Prestack

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (A : Type u') [Category.{v'} A]

/-- The sheafification (stackification) functor `L : PreStk → Stk → PreStk`: sheafify a prestack
(the left adjoint `presheafToSheaf` of the inclusion `Stk ↪ PreStk`) and regard the resulting
stack as a prestack. A map `f` is an étale equivalence iff `L(f)` is an isomorphism. This is
Mathlib's `CategoryTheory.sheafification J A`, under GR's name.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.3.4, unnumbered.
Catalogue: ht-con-sheafification. -/
noncomputable abbrev stackification [HasWeakSheafify J A] : (Cᵒᵖ ⥤ A) ⥤ Cᵒᵖ ⥤ A :=
  sheafification J A

section Truncation

variable (coconn : ℕ → ObjectProperty C) (n : ℕ)

/-- The left adjoint to the restriction `Stk → ≤ⁿStk`. It is the composite
`≤ⁿStk ↪ ≤ⁿPreStk → PreStk → Stk` of the inclusion, the left Kan extension along
`≤ⁿSch^aff ↪ Sch^aff`, and sheafification. Here `≤ⁿStk` denotes the category of sheaves on
`≤ⁿSch^aff` for the topology induced by `J`. This is Mathlib's
`Functor.sheafPullbackConstruction.sheafPullback` along `≤ⁿSch^aff ↪ Sch^aff`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.6.1, unnumbered.
Catalogue: ht-con-left-adjoint-to-the-truncation-functor-stk-stk. -/
noncomputable def truncationLeftAdjoint
    [∀ F : (coconn n).FullSubcategoryᵒᵖ ⥤ A, (coconn n).ι.op.HasLeftKanExtension F]
    [HasWeakSheafify J A] :
    Sheaf ((coconn n).ι.inducedTopology J) A ⥤ Sheaf J A :=
  Functor.sheafPullbackConstruction.sheafPullback (coconn n).ι A
    ((coconn n).ι.inducedTopology J) J

/-- The colocalization functor `ᴸτ≤ⁿ : Stk → Stk`, `Y ↦ L(LKE_{≤ⁿSch^aff ↪ Sch^aff}(≤ⁿY))`:
restriction of a stack to `≤ⁿSch^aff` followed by `L ∘ LKE`. As a functor to prestacks it is
`L ∘ τ≤ⁿ`, with `τ≤ⁿ = LKE ∘ (restriction)` the truncation of prestacks.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.6.2, unnumbered.
Catalogue: ht-con-colocalization-functor-on-stacks. -/
noncomputable def truncationColocalization
    [∀ F : (coconn n).FullSubcategoryᵒᵖ ⥤ A, (coconn n).ι.op.HasLeftKanExtension F]
    [HasWeakSheafify J A] : Sheaf J A ⥤ Sheaf J A :=
  (coconn n).ι.sheafPushforwardContinuous A ((coconn n).ι.inducedTopology J) J ⋙
    truncationLeftAdjoint J A coconn n

variable (ft : ObjectProperty C)

/-- The category `≤ⁿNearStk^lft` of `n`-truncated near-stacks locally of finite type: the
localization of `≤ⁿPreStk^lft = Funct((≤ⁿSch^aff_ft)ᵒᵖ, Spc)` for the étale topology, i.e. the
sheaves on `≤ⁿSch^aff_ft` (the affines in `coconn n ⊓ ft`) for the topology induced by `J`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.7.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.7.1–2.7.3, unnumbered.
Catalogue: ht-con-localization-of-n-truncated-finite-type-prestacks-for-tale-d. -/
abbrev TruncatedNearStackLft : Type _ :=
  Sheaf ((coconn n ⊓ ft).ι.inducedTopology J) A

/-- The localization functor `≤ⁿL^lft : ≤ⁿPreStk^lft → ≤ⁿNearStk^lft → ≤ⁿPreStk^lft`: the
stackification of functors on `(≤ⁿSch^aff_ft)ᵒᵖ` for the topology induced by `J`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.7.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.7.1–2.7.3, unnumbered.
Catalogue: ht-con-localization-of-n-truncated-finite-type-prestacks-for-tale-d. -/
noncomputable def truncatedLftLocalization
    [HasWeakSheafify ((coconn n ⊓ ft).ι.inducedTopology J) A] :
    ((coconn n ⊓ ft).FullSubcategoryᵒᵖ ⥤ A) ⥤ (coconn n ⊓ ft).FullSubcategoryᵒᵖ ⥤ A :=
  stackification ((coconn n ⊓ ft).ι.inducedTopology J) A

end Truncation

section Laft

variable (coconn : ℕ → ObjectProperty C) (ft : ObjectProperty C)

/-- The category `NearStk^laft` of near-stacks locally almost of finite type: the localization of
`PreStk^laft = Funct((<∞Sch^aff_ft)ᵒᵖ, Spc)` for the étale topology, i.e. the sheaves on
`<∞Sch^aff_ft`, the affines in `(⨆ n, coconn n) ⊓ ft` (eventually coconnective and in `ft`), for
the topology induced by `J`, which stands for the étale topology. Ours: `A` is a 1-category and
the sheaf condition is the ordinary one, so GR's `Spc`-valued descent is not an instance.
Not claimed: that a sieve covers for the induced topology iff its image covers for `J`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.9.2, unnumbered.
Catalogue: ht-con-localization-of-prestacks-locally-almost-of-finite-type-for. -/
abbrev NearStackLaft : Type _ :=
  Sheaf (((⨆ n, coconn n) ⊓ ft).ι.inducedTopology J) A

/-- The localization functor on prestacks locally almost of finite type. It is the
stackification of functors on `(<∞Sch^aff_ft)ᵒᵖ`, for the topology induced by `J`. Here
`<∞Sch^aff_ft` denotes the affines in `(⨆ n, coconn n) ⊓ ft`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.9.2, unnumbered.
Catalogue: ht-con-localization-of-prestacks-locally-almost-of-finite-type-for. -/
noncomputable def laftLocalization
    [HasWeakSheafify (((⨆ n, coconn n) ⊓ ft).ι.inducedTopology J) A] :
    (((⨆ n, coconn n) ⊓ ft).FullSubcategoryᵒᵖ ⥤ A) ⥤
      ((⨆ n, coconn n) ⊓ ft).FullSubcategoryᵒᵖ ⥤ A :=
  stackification (((⨆ n, coconn n) ⊓ ft).ι.inducedTopology J) A

/-- A stack is locally almost of finite type if its underlying prestack is, i.e. if it lies in
`Stk^laft := Stk ∩ PreStk^laft`. By GR's identification (Ch. 2 §1.7), a prestack `Y` is laft
if and only if two conditions hold:
* `Y` is the right Kan extension of its restriction to the eventually coconnective affines
  `ec := ⨆ n, coconn n`;
* that restriction is the left Kan extension of its further restriction to `<∞Sch^aff_ft`,
  the affines in `ec ⊓ ft`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.9.6, unnumbered.
Catalogue: ht-def-stack-locally-almost-of-finite-type. -/
def IsStackLaft : ObjectProperty (Sheaf J A) := fun Y =>
  Y.obj.IsRightKanExtension (𝟙 ((⨆ n, coconn n).ι.op ⋙ Y.obj)) ∧
    ((⨆ n, coconn n).ι.op ⋙ Y.obj).IsLeftKanExtension
      (𝟙 ((ObjectProperty.ιOfLE (inf_le_left : (⨆ n, coconn n) ⊓ ft ≤ _)).op ⋙
        (⨆ n, coconn n).ι.op ⋙ Y.obj))

/-- The category `Stk^laft` of stacks locally almost of finite type, a full subcategory of `Stk`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.9.6, unnumbered.
Catalogue: ht-def-stack-locally-almost-of-finite-type. -/
abbrev StackLaft : Type _ :=
  (IsStackLaft J A coconn ft).FullSubcategory

end Laft

end AlgebraicGeometry.Prestack

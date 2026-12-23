import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Renormalized
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe w' t w v u

open ComplementaryLemmas CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `C` is the ind-completion `Ind(P)` of its full subcategory `P`: `C` has small coproducts, `P` is
exactly the compact objects, and `P` generates (no nonzero `c[n] ⟶ X` for `c ∈ P` forces `X ≅ 0`).
See more: agkrrv-restricted-variation, §E.1.1, unnumbered.
Catalogue: rt-def-sheaves-quasi-compact-scheme-ind-constructible-objects. -/
def IsIndCompletion (P : ObjectProperty C) : Prop :=
  (∀ J : Type t, HasColimitsOfShape (Discrete J) C) ∧ (∀ X, P X ↔ IsHomCoproductCompact X) ∧
    ∀ X : C, (∀ c, P c → ∀ (n : ℤ) (g : c⟦n⟧ ⟶ X), g = 0) → IsZero X

/-- The renormalization `Ind(P)` of `P ⊆ C`: pretriangulated, `ins : P ↪ Ind(P)` fully faithful
exhibiting it as `Ind(P)`, `un-ren : Ind(P) → C` exact, continuous, restricting to `P ↪ C`.
See more: agkrrv-restricted-variation, §F.5.1.
Catalogue: rt-def-renormalized-category-sheaves-shv-ren. -/
structure Renormalization (P : ObjectProperty C) where
  /-- The category `Ind(P)`. -/
  Ren : Type w'
  [category : Category.{v} Ren] [preadditive : Preadditive Ren] [hasZeroObject : HasZeroObject Ren]
  [hasShift : HasShift Ren ℤ] [shiftFunctor_additive : ∀ n : ℤ, (shiftFunctor Ren n).Additive]
  [pretriangulated : Pretriangulated Ren]
  /-- `ins : P ↪ Ind(P)`. -/
  ins : P.FullSubcategory ⥤ Ren
  /-- `ins` is fully faithful. -/
  fullyFaithful : ins.FullyFaithful
  /-- `Ren = Ind(ess. image of ins)`. -/
  isIndCompletion : IsIndCompletion.{t} ins.essImage
  /-- `un-ren : Ind(P) → C`. -/
  unRen : Ren ⥤ C
  [commShift : unRen.CommShift ℤ] [isTriangulated : unRen.IsTriangulated]
  [preservesCoproducts : ∀ J : Type t, PreservesColimitsOfShape (Discrete J) unRen]
  /-- `un-ren ∘ ins` is the inclusion of `P`. -/
  insUnRen : ins ⋙ unRen ≅ P.ι

attribute [instance] Renormalization.category Renormalization.preadditive Renormalization.hasShift
  Renormalization.hasZeroObject Renormalization.shiftFunctor_additive Renormalization.commShift
  Renormalization.pretriangulated Renormalization.isTriangulated Renormalization.preservesCoproducts

end CategoryTheory.ObjectProperty

namespace AlgebraicGeometry

set_option linter.checkUnivs false in
/-- A sheaf-theoretic context: `Shv(Y)^constr ⊆ Shv(Y)` with `Shv(Y) = Ind(Shv(Y)^constr)` on
quasi-compact `Y`, and symmetric monoidal `⊗^*`, `⊗^!` (the default) ind-extended from
`Shv(Y)^constr`: exact (commuting with the shift, triangulated) and continuous in each variable,
`Shv(Y)^constr` closed under them with their units.
See more: agkrrv-restricted-variation, §1.1.4, unnumbered.
Catalogue: rt-con-ind-completion-constructible-sheaves. -/
structure SheafTheoreticContext (k : Type u) [Field k] extends
    MicrolocalSheafTheory.{w, v, u} k where
  /-- `Shv(Y)^constr`. -/ constr (Y : Over (Spec (.of k))) : ObjectProperty (Shv Y)
  /-- `Shv(Y) = Ind(Shv(Y)^constr)` for `Y` quasi-compact. -/
  isIndCompletion (Y : Over (Spec (.of k))) [CompactSpace Y.left] :
    ObjectProperty.IsIndCompletion.{v} (constr Y)
  /-- `⊗^*`. -/ star (Y : Over (Spec (.of k))) : MonoidalCategory (Shv Y)
  /-- `⊗^!`. -/ shriek (Y : Over (Spec (.of k))) : MonoidalCategory (Shv Y)
  /-- `⊗^*` is symmetric. -/
  starSymmetric (Y : Over (Spec (.of k))) : @SymmetricCategory _ _ (star Y)
  /-- `⊗^!` is symmetric. -/
  shriekSymmetric (Y : Over (Spec (.of k))) : @SymmetricCategory _ _ (shriek Y)
  /-- `F ⊗^* -` is continuous. -/
  star_continuous (Y : Over (Spec (.of k))) (F : Shv Y) (J : Type v) :
    PreservesColimitsOfShape (Discrete J) (@tensorLeft _ _ (star Y) F)
  /-- `F ⊗^! -` is continuous. -/
  shriek_continuous (Y : Over (Spec (.of k))) (F : Shv Y) (J : Type v) :
    PreservesColimitsOfShape (Discrete J) (@tensorLeft _ _ (shriek Y) F)
  /-- `F ⊗^* -` commutes with the shift. -/
  star_commShift (Y : Over (Spec (.of k))) (F : Shv Y) :
    (@tensorLeft _ _ (star Y) F).CommShift ℤ
  /-- `F ⊗^! -` commutes with the shift. -/
  shriek_commShift (Y : Over (Spec (.of k))) (F : Shv Y) :
    (@tensorLeft _ _ (shriek Y) F).CommShift ℤ
  /-- `F ⊗^* -` is triangulated. -/
  star_isTriangulated (Y : Over (Spec (.of k))) (F : Shv Y) :
    letI := star_commShift Y F
    (@tensorLeft _ _ (star Y) F).IsTriangulated
  /-- `F ⊗^! -` is triangulated. -/
  shriek_isTriangulated (Y : Over (Spec (.of k))) (F : Shv Y) :
    letI := shriek_commShift Y F
    (@tensorLeft _ _ (shriek Y) F).IsTriangulated
  /-- `Shv(Y)^constr` is closed under `⊗^*`. -/
  star_constr (Y : Over (Spec (.of k))) {F G : Shv Y} :
    constr Y F → constr Y G → constr Y (@tensorObj _ _ (star Y).toMonoidalCategoryStruct F G)
  /-- `Shv(Y)^constr` is closed under `⊗^!`. -/
  shriek_constr (Y : Over (Spec (.of k))) {F G : Shv Y} :
    constr Y F → constr Y G → constr Y (@tensorObj _ _ (shriek Y).toMonoidalCategoryStruct F G)
  /-- The `⊗^*`-unit (constant sheaf) is constructible. -/
  star_unit (Y : Over (Spec (.of k))) :
    constr Y (@tensorUnit _ _ (star Y).toMonoidalCategoryStruct)
  /-- The `⊗^!`-unit (dualizing sheaf) is constructible. -/
  shriek_unit (Y : Over (Spec (.of k))) :
    constr Y (@tensorUnit _ _ (shriek Y).toMonoidalCategoryStruct)

namespace SheafTheoreticContext

variable {k : Type u} [Field k] (𝒞 : SheafTheoreticContext.{w, v, u} k)
  (Y : Over (Spec (.of k)))

/-- `Shv_N(Y)_constr = Shv_N(Y) ∩ Shv(Y)_constr`, `Y` a scheme: constructible, `SingSupp ⊆ N`.
See more: agkrrv-restricted-variation, §E.5.5, unnumbered.
Catalogue: rt-def-shv-n-constr-shv-n-access. -/
def constrWithSingSupp (N : Set (CotangentVector Y)) : ObjectProperty (𝒞.Shv Y) :=
  𝒞.constr Y ⊓ fun F => 𝒞.singSupp F ⊆ N

/-- `Shv_N(Y)_access = Ind(Shv_N(Y)_constr)`, `N` closed conical, with (E.9) `un-ren` to `Shv(Y)`.
See more: agkrrv-restricted-variation, §E.5.5, unnumbered.
Catalogue: rt-def-shv-n-constr-shv-n-access. -/
abbrev AccessWithSingSupp
    (N : {N : Set (CotangentVector Y) // IsClosed N ∧ MicrolocalSheafTheory.IsConical N}) :=
  (𝒞.constrWithSingSupp Y N.1).Renormalization.{w, v}

end SheafTheoreticContext

namespace MicrolocalSheafTheory.SheavesOnStack

variable {k : Type u} [Field k] {P : MicrolocalSheafTheory.{w, v, u} k} [SheafFamily P]
  {𝒳 : ArtinStack (Spec (.of k))}

/-- The singular support `SingSupp(F) ⊆ T*Y` of `F ∈ Shv(Y)` (on the atlas): the intersection of
the conical Zariski-closed descending `N` with `F ∈ Shv_N(Y)`.
See more: agkrrv-restricted-variation, §F.6.3.
Catalogue: rt-def-category-sheaves-stack-singular-support-n. -/
def singSupp (F : P.SheavesOnStack 𝒳) : Set (CotangentVector (ArtinStack.atlas 𝒳)) :=
  ⋂ (N : ArtinStack.ConicalSubset 𝒳) (_ : withSingSupp N F), N.1

variable (P) in
/-- `Shv(Y)^ren = Ind(Shv(Y)_constr)` with `un-ren_Y : Shv(Y)^ren → Shv(Y)`, `Y` quasi-compact.
See more: agkrrv-restricted-variation, §F.5.1.
Catalogue: rt-def-renormalized-category-sheaves-shv-ren. -/
abbrev Renormalized (_hY : 𝒳.IsQuasiCompact) :=
  (constructible (P := P) (𝒳 := 𝒳)).Renormalization.{w', u}

variable (N : ArtinStack.ConicalSubset 𝒳)

/-- `Shv_N(Y)^constr = Shv_N(Y) ∩ Shv(Y)^constr` on an algebraic stack.
See more: agkrrv-restricted-variation, §F.6.6.
Catalogue: rt-def-constructible-renormalized-singular-support-categories-quasi. -/
def constructibleWithSingSupp : ObjectProperty (P.SheavesOnStack 𝒳) :=
  withSingSupp N ⊓ constructible

variable (P) in
/-- `Shv_N(Y)^ren = Ind(Shv_N(Y)^constr)`, `Y` quasi-compact, with (F.11) `un-ren` to `Shv(Y)`.
See more: agkrrv-restricted-variation, §F.6.6.
Catalogue: rt-def-constructible-renormalized-singular-support-categories-quasi. -/
abbrev RenormalizedWithSingSupp (_hY : 𝒳.IsQuasiCompact) :=
  (constructibleWithSingSupp (P := P) N).Renormalization.{w', u}

variable (P) in
/-- `Shv(Y)^ren = lim_U Shv(U)^ren` (F.10), `Y` any, as a colimit: `j_! ⊣ j^*` on quasi-compact
opens with `j_!` fully faithful, `j^*` exact, continuous and compatible with the transition
functors `Shv(Y_W)^ren → Shv(Y_V)^ren`, `V ⊆ W`; compactly generated by the `j_!(ins F)`,
`F ∈ Shv(Y_V)_constr`; `un-ren` exact, continuous, commuting with `j^*`.
See more: agkrrv-restricted-variation, §F.5.8 (formula F.10).
Catalogue: rt-def-renormalized-category-sheaves-general-algebraic-stack. -/
structure QuasiCompactRestriction.Renormalized (ρ : QuasiCompactRestriction 𝒳) where
  /-- `Shv(Y_V)^ren`. -/
  ren (V : 𝒳.QuasiCompactOpen) : SheavesOnStack.Renormalized.{w'} P (ρ.isQuasiCompact V)
  /-- The category `Shv(Y)^ren`. -/
  Ren : Type w'
  [category : Category.{u + 1} Ren] [preadditive : Preadditive Ren]
  [hasZeroObject : HasZeroObject Ren] [hasShift : HasShift Ren ℤ]
  [shiftFunctor_additive : ∀ n : ℤ, (shiftFunctor Ren n).Additive]
  [pretriangulated : Pretriangulated Ren]
  /-- `j_!`. -/ extend (V : 𝒳.QuasiCompactOpen) : (ren V).Ren ⥤ Ren
  /-- `j^*`, the transition functor of (F.10). -/
  restrict (V : 𝒳.QuasiCompactOpen) : Ren ⥤ (ren V).Ren
  /-- `j_! ⊣ j^*`. -/ adj (V : 𝒳.QuasiCompactOpen) : extend V ⊣ restrict V
  /-- `j_!` is fully faithful (`j^* ∘ j_! ≅ 𝟭`). -/
  extend_fullyFaithful (V : 𝒳.QuasiCompactOpen) : (extend V).FullyFaithful
  /-- `j^*` commutes with the shift. -/
  [restrict_commShift : ∀ V : 𝒳.QuasiCompactOpen, (restrict V).CommShift ℤ]
  /-- `j^*` is triangulated. -/
  [restrict_isTriangulated : ∀ V : 𝒳.QuasiCompactOpen, (restrict V).IsTriangulated]
  /-- `j^*` is continuous. -/
  [restrict_preservesCoproducts : ∀ (V : 𝒳.QuasiCompactOpen) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (restrict V)]
  /-- The transition functor `Shv(Y_W)^ren → Shv(Y_V)^ren` of (F.10), `V ⊆ W`. -/
  trans (V W : 𝒳.QuasiCompactOpen) (h : V.1 ≤ W.1) : (ren W).Ren ⥤ (ren V).Ren
  /-- The `j^*` form a cone over (F.10): `j_{V,W}^* ∘ j_W^* ≅ j_V^*`. -/
  restrictTrans (V W : 𝒳.QuasiCompactOpen) (h : V.1 ≤ W.1) :
    restrict W ⋙ trans V W h ≅ restrict V
  /-- `Shv(Y)^ren` is compactly generated by the `j_!(ins F)`. -/
  isIndCompletion : ObjectProperty.IsIndCompletion.{u} fun X : Ren =>
    ∃ V c, Nonempty ((extend V).obj ((ren V).ins.obj c) ≅ X)
  /-- `un-ren_Y`. -/ unRen : Ren ⥤ P.SheavesOnStack 𝒳
  /-- `un-ren_Y` commutes with the shift. -/ [unRen_commShift : unRen.CommShift ℤ]
  /-- `un-ren_Y` is triangulated. -/ [unRen_isTriangulated : unRen.IsTriangulated]
  /-- `un-ren_Y` is continuous. -/
  [unRen_preservesCoproducts : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) unRen]
  /-- `j^* ∘ un-ren_Y = un-ren_{Y_V} ∘ j^*`. -/
  restrictUnRen (V : 𝒳.QuasiCompactOpen) : restrict V ⋙ (ren V).unRen ≅ unRen ⋙ ρ.restrict V

attribute [instance] QuasiCompactRestriction.Renormalized.category
  QuasiCompactRestriction.Renormalized.preadditive QuasiCompactRestriction.Renormalized.hasShift
  QuasiCompactRestriction.Renormalized.hasZeroObject
  QuasiCompactRestriction.Renormalized.pretriangulated
  QuasiCompactRestriction.Renormalized.shiftFunctor_additive
  QuasiCompactRestriction.Renormalized.restrict_commShift
  QuasiCompactRestriction.Renormalized.restrict_isTriangulated
  QuasiCompactRestriction.Renormalized.restrict_preservesCoproducts
  QuasiCompactRestriction.Renormalized.unRen_commShift
  QuasiCompactRestriction.Renormalized.unRen_isTriangulated
  QuasiCompactRestriction.Renormalized.unRen_preservesCoproducts

/-- The `!`-pullback `φ^! : Shv(pt/G)^ren → Shv(Y/G)^ren` for a scheme `Y` with an action of `G`:
exact, continuous, sending `ins(Shv(pt/G)^constr)` into `ins(Shv(Y/G)^constr)` (the ind-extension of
`φ^!` on `Shv^constr`), symmetric monoidal for the given (`⊗^!`) structures, and `φ^!` on `Shv`
after `un-ren`.
See more: agkrrv-restricted-variation, §F.5.6.
Catalogue: rt-con-monoidal-pullback-functor-shv-ren-shv-ren. -/
structure MonoidalShriekPullback {𝒴 : ArtinStack (Spec (.of k))} (φ : 𝒳.Hom 𝒴)
    {h₁ : 𝒳.IsQuasiCompact} {h₂ : 𝒴.IsQuasiCompact} (R₁ : Renormalized.{w'} P h₁)
    (R₂ : Renormalized.{w'} P h₂) [MonoidalCategory R₁.Ren] [SymmetricCategory R₁.Ren]
    [MonoidalCategory R₂.Ren] [SymmetricCategory R₂.Ren] where
  /-- `φ^! : Shv(pt/G)^ren → Shv(Y/G)^ren`. -/
  functor : R₂.Ren ⥤ R₁.Ren
  /-- `φ^!` commutes with the shift. -/ [commShift : functor.CommShift ℤ]
  /-- `φ^!` is triangulated. -/ [isTriangulated : functor.IsTriangulated]
  /-- `φ^!` is continuous. -/
  [preservesCoproducts : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) functor]
  /-- `φ^!` sends `ins(Shv(pt/G)^constr)` into `ins(Shv(Y/G)^constr)`. -/
  functor_ins (X : R₂.Ren) : R₂.ins.essImage X → R₁.ins.essImage (functor.obj X)
  /-- `φ^!` is symmetric monoidal. -/
  [braided : functor.Braided]
  /-- `un-ren ∘ φ^! ≅ φ^! ∘ un-ren`. -/
  functorUnRen : functor ⋙ R₁.unRen ≅ R₂.unRen ⋙ pullback φ

attribute [instance] MonoidalShriekPullback.braided MonoidalShriekPullback.commShift
  MonoidalShriekPullback.isTriangulated MonoidalShriekPullback.preservesCoproducts

end MicrolocalSheafTheory.SheavesOnStack

end AlgebraicGeometry

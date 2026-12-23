import Canon.AlgebraicGeometry.IndCoh.Monoidal
import Canon.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Triangulated.Orthogonal

universe w v u

open CategoryTheory Limits

namespace CategoryTheory

namespace ObjectProperty

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)

/-- A full thick subcategory `T'` of `T` (given by the predicate `P`) is *left admissible* if the
inclusion `T' ↪ T` has a left adjoint. Its left orthogonal `⊥(T')` is Mathlib's
`P.leftOrthogonal`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.1.4.
Catalogue: rt-def-admissible-subcategory-semiorthogonal-decomposition. -/
structure IsLeftAdmissible : Prop where
  isThick : P.IsThick
  isRightAdjoint : P.ι.IsRightAdjoint

/-- `⊥(T') ⇄ T ⇄ T'` is a *short exact sequence of triangulated categories*: `T'` is left
admissible and closed under direct sums (indexed by types in the morphism universe).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.1.4.
Catalogue: rt-def-admissible-subcategory-semiorthogonal-decomposition. -/
structure IsLeftAdmissibleShortExact : Prop extends P.IsLeftAdmissible where
  isClosedUnderCoproducts (J : Type v) : P.IsClosedUnderColimitsOfShape (Discrete J)

end ObjectProperty

namespace EvenCentralAction

variable {A : Type w} [CommRing A] {𝒜 : ℕ → AddSubgroup A} [GradedRing 𝒜]
  {E : Type u} [Category.{v} E] [Preadditive E] [HasShift E ℤ] (φ : EvenCentralAction 𝒜 E)

/-- `T_{Spec(A) - Y_a} ⊂ T` for `a ∈ A` homogeneous of degree `2i`: the objects `t` for which
`a : t → t[2i]` is an isomorphism.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.1.2.
Catalogue: rt-def-subcategory-supported-away-ya. -/
def supportedAway {i : ℕ} (a : 𝒜 i) : ObjectProperty E :=
  fun t => IsIso ((φ.act i a).app t)

/-- `T_{Y_a} := ⊥(T_{Spec(A) - Y_a})`: the objects with no nonzero map to an object on which `a`
acts invertibly.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.1.6.
Catalogue: rt-con-subcategory-t-ya-functor-co-loc. -/
def supportedOnZeroLocus {i : ℕ} (a : 𝒜 i) : ObjectProperty E :=
  (φ.supportedAway a).leftOrthogonal

/-- `T_Y := ⋂_a T_{Y_a}` for a conical Zariski-closed `Y ⊆ Spec(A)`, the intersection over
homogeneous `a ∈ A` vanishing on `Y` (`Y ⊆ Y_a`): an alias of `EvenCentralAction.withSupport`
of `IndCoh.Monoidal` on the conical closed `Y`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.3.1.
Catalogue: rt-def-subcategory-t-y-associated-conical-closed-subset. -/
abbrev supportedOn (Y : {Y : Set (PrimeSpectrum A) // PrimeSpectrum.IsConicalClosed 𝒜 Y}) :
    ObjectProperty E :=
  φ.withSupport Y.1

/-- `Loc_a : T → T_{Spec(A) - Y_a} → T`, the left adjoint of the inclusion followed by the
inclusion (in AG, `t ↦ hocolim(t → t[2k] → t[4k] → ⋯)`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.1.2, equation (3.2).
Catalogue: rt-con-localization-functor-loc. -/
noncomputable def loc {i : ℕ} (a : 𝒜 i) [(φ.supportedAway a).ι.IsRightAdjoint] : E ⥤ E :=
  (φ.supportedAway a).ι.leftAdjoint ⋙ (φ.supportedAway a).ι

/-- The unit `t → Loc_a(t)` of the adjunction `T ⇄ T_{Spec(A) - Y_a}`, the second map of the
triangle `co-Loc_a(t) → t → Loc_a(t)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.1.2, equation (3.2).
Catalogue: rt-con-localization-functor-loc. -/
noncomputable def locUnit {i : ℕ} (a : 𝒜 i) [(φ.supportedAway a).ι.IsRightAdjoint] :
    𝟭 E ⟶ φ.loc a :=
  (Adjunction.ofIsRightAdjoint (φ.supportedAway a).ι).unit

/-- `co-Loc_a : T → T_{Y_a} → T`, the right adjoint of the inclusion `T_{Y_a} ↪ T` followed by
the inclusion.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.1.6.
Catalogue: rt-con-subcategory-t-ya-functor-co-loc. -/
noncomputable def coLoc {i : ℕ} (a : 𝒜 i) [(φ.supportedOnZeroLocus a).ι.IsLeftAdjoint] :
    E ⥤ E :=
  (φ.supportedOnZeroLocus a).ι.rightAdjoint ⋙ (φ.supportedOnZeroLocus a).ι

/-- The counit `co-Loc_a(t) → t` of the adjunction `T_{Y_a} ⇄ T`, the first map of the triangle
`co-Loc_a(t) → t → Loc_a(t)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §3.1.6.
Catalogue: rt-con-subcategory-t-ya-functor-co-loc. -/
noncomputable def coLocCounit {i : ℕ} (a : 𝒜 i) [(φ.supportedOnZeroLocus a).ι.IsLeftAdjoint] :
    φ.coLoc a ⟶ 𝟭 E :=
  (Adjunction.ofIsLeftAdjoint (φ.supportedOnZeroLocus a).ι).counit

end EvenCentralAction

end CategoryTheory

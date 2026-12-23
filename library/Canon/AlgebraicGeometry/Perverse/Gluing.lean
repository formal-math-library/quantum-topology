import Canon.AlgebraicGeometry.Perverse.Notation
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Topology.Sheaves.Functors

universe w v₁ v₂ u₁ u₂ u

open CategoryTheory Limits TopologicalSpace

namespace TopCat.Sheaf

variable {X Y : TopCat.{w}} (f : Y ⟶ X)
  (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{w})

/-- The inverse image `O|_Y := f⁻¹O` of a sheaf of rings `O` on `X` along `f : Y ⟶ X`
(Mathlib's sheaf pullback with values in `RingCat`). For `f` the inclusion `j` of `U` or `i` of
`F`, it is the sheaf of rings `O|_U`, `O|_F` of the source.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.1, unnumbered (construction).
Catalogue: rt-con-gluing-functors-open-closed-decomposition. -/
noncomputable def ringPullback : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) RingCat.{w} :=
  (TopCat.Sheaf.pullback RingCat.{w} f).obj O

/-- The unit `O ⟶ f_* f⁻¹O` of the adjunction `f⁻¹ ⊣ f_*` for sheaves of rings. It is the
morphism of sheaves of rings along which Mathlib's `SheafOfModules.pushforward` (`f_*`) and
`SheafOfModules.pullback` (`f^*`) of `O`-modules are taken.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.1, unnumbered (construction).
Catalogue: rt-con-gluing-functors-open-closed-decomposition. -/
noncomputable def ringPullbackUnit : O ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{w}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj (ringPullback f O) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{w} f).unit.app O

/-- The direct image of `O|_Y`-modules has a left adjoint, so `SheafOfModules.pullback` along
`ringPullbackUnit f O` (the inverse image `f^*` of modules) is defined.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.1, unnumbered (construction).
Catalogue: rt-con-gluing-functors-open-closed-decomposition. -/
instance isRightAdjoint_pushforward_ringPullbackUnit :
    (SheafOfModules.pushforward.{w} (ringPullbackUnit f O)).IsRightAdjoint := by
  have : (PresheafOfModules.pushforward.{w} (F := Opens.map f) (R := (ringPullback f O).obj)
      (ringPullbackUnit f O).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top _)
  infer_instance

end TopCat.Sheaf

namespace TopologicalSpace.Opens

variable {X : TopCat.{w}} (U : Opens X)

/-- The closed complement `F = X ∖ U` of an open subset `U` of `X`, with the subspace topology.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.1, unnumbered (construction).
Catalogue: rt-con-gluing-functors-open-closed-decomposition. -/
def closedComplement : TopCat.{w} :=
  TopCat.of ↥((U : Set X)ᶜ)

/-- The closed inclusion `i : F ⟶ X` of the complement `F = X ∖ U` of an open `U`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.1, unnumbered (construction).
Catalogue: rt-con-gluing-functors-open-closed-decomposition. -/
def closedComplementι : U.closedComplement ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

section Closed

variable (A : Type*) [Category.{w} A]

/-- Sections with support in the closed complement, `i^! : Sh(X) ⥤ Sh(F)`. It is the right
adjoint of the direct image `i_* = i_!` along `i : F ⟶ X` (left exact). Its existence is an
argument. No instance of it is provided for non-empty `F` (for `A = ModuleCat R` it is `Γ_F`,
which Mathlib does not construct).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.1, unnumbered (construction).
Catalogue: rt-con-gluing-functors-open-closed-decomposition. -/
noncomputable def iUpperShriek [(TopCat.Sheaf.pushforward A U.closedComplementι).IsLeftAdjoint] :
    X.Sheaf A ⥤ U.closedComplement.Sheaf A :=
  (TopCat.Sheaf.pushforward A U.closedComplementι).rightAdjoint

end Closed

section Open

variable (A : Type*) [Category.{w} A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- Extension by zero `j_! : Sh(U) ⥤ Sh(X)` along the open inclusion `j : U ⟶ X`. It is the
left adjoint of the restriction `j^*` (exact). Its existence is an argument; for
`A = ModuleCat R` it holds for every `U`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.1, unnumbered (construction).
Catalogue: rt-con-gluing-functors-open-closed-decomposition. -/
noncomputable def jLowerShriek [(TopCat.Sheaf.pullback A U.inclusion').IsRightAdjoint] :
    ((toTopCat X).obj U).Sheaf A ⥤ X.Sheaf A :=
  (TopCat.Sheaf.pullback A U.inclusion').leftAdjoint

end Open

section Modules

variable (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{w})

/-- Extension by zero `j_! : M(U, O|_U) ⥤ M(X, O)` for sheaves of modules over a sheaf of rings
`O`. It is the left adjoint of `j^* = SheafOfModules.pullback (ringPullbackUnit U.inclusion' O)`
(exact). Its existence is an argument; no instance of it is provided.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.1, unnumbered (construction).
Catalogue: rt-con-gluing-functors-open-closed-decomposition. -/
noncomputable def jLowerShriekModule
    [(SheafOfModules.pullback.{w} (TopCat.Sheaf.ringPullbackUnit U.inclusion' O)).IsRightAdjoint] :
    SheafOfModules.{w} (TopCat.Sheaf.ringPullback U.inclusion' O) ⥤ SheafOfModules.{w} O :=
  (SheafOfModules.pullback.{w} (TopCat.Sheaf.ringPullbackUnit U.inclusion' O)).leftAdjoint

/-- Sections with support in `F`, `i^! : M(X, O) ⥤ M(F, O|_F)`, for sheaves of modules over a
sheaf of rings `O`. It is the right adjoint of
`i_* = SheafOfModules.pushforward (ringPullbackUnit U.closedComplementι O)` (left exact). Its
existence is an argument; no instance of it is provided.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.4.1, unnumbered (construction).
Catalogue: rt-con-gluing-functors-open-closed-decomposition. -/
noncomputable def iUpperShriekModule
    [(SheafOfModules.pushforward.{w}
      (TopCat.Sheaf.ringPullbackUnit U.closedComplementι O)).IsLeftAdjoint] :
    SheafOfModules.{w} O ⥤ SheafOfModules.{w} (TopCat.Sheaf.ringPullback U.closedComplementι O) :=
  (SheafOfModules.pushforward.{w}
    (TopCat.Sheaf.ringPullbackUnit U.closedComplementι O)).rightAdjoint

end Modules

end TopologicalSpace.Opens

namespace CategoryTheory.Triangulated.PerverseFourFunctorFormalism

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  [∀ X, IsTriangulated (D X)] (P : PerverseFourFunctorFormalism C D)

/-- The perverse direct image `ᵖf_* := ᵖH^0 Rf_* : Perv(X) ⥤ Perv(Y)` along a map `f` that is
affine (through `u : C ⥤ Scheme`). It is `Rf_*` followed by perverse `H^0`, and is right exact.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §4.1, unnumbered, prose, following 4.1.2.
Catalogue: rt-con-functors-pf-pf-perverse-sheaves-f-affine. -/
noncomputable def perversePushforward (u : C ⥤ AlgebraicGeometry.Scheme.{u}) {X Y : C}
    (f : X ⟶ Y) [AlgebraicGeometry.IsAffineHom (u.map f)] :
    (P.perverse X).heart.FullSubcategory ⥤ (P.perverse Y).heart.FullSubcategory :=
  P.heartPushforward P.perverse f

/-- The perverse direct image with proper supports `ᵖf_! := ᵖH^0 Rf_! : Perv(X) ⥤ Perv(Y)` along
a map `f` that is affine (through `u : C ⥤ Scheme`). It is `Rf_!` followed by perverse `H^0`,
and is left exact.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §4.1, unnumbered, prose, following 4.1.2.
Catalogue: rt-con-functors-pf-pf-perverse-sheaves-f-affine. -/
noncomputable def perversePushforwardProper (u : C ⥤ AlgebraicGeometry.Scheme.{u}) {X Y : C}
    (f : X ⟶ Y) [AlgebraicGeometry.IsAffineHom (u.map f)] :
    (P.perverse X).heart.FullSubcategory ⥤ (P.perverse Y).heart.FullSubcategory :=
  P.heartPushforwardProper P.perverse f

end CategoryTheory.Triangulated.PerverseFourFunctorFormalism

import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import Mathlib.GroupTheory.GroupAction.ConjAct
import Canon.AlgebraicGeometry.FundamentalGroup.Etale

universe u

open CategoryTheory Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.EtaleFundamentalGroup

variable {X S : Scheme.{u}}

/-- Finite étale morphisms are stable under base change (both properties are), so base change
`Y ↦ Y ×_S X` is a functor `FEt_S ⥤ FEt_X` (Mathlib's `MorphismProperty.Over.pullback`). This is
plumbing for that base-change functor, used by `map`: instance search does not find it unaided.
See more: Simpson, Higgs bundles and local systems, §4, unnumbered (prose), p. 54.
Catalogue: rt-def-homotopy-exact-sequence-algebraic-fundamental-group. -/
instance isStableUnderBaseChange_isFinite_inf_etale :
    (@IsFinite ⊓ @Etale : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
  MorphismProperty.IsStableUnderBaseChange.inf

/-- The homomorphism `f_* : π₁(X, x̄) →* π₁(S, f(x̄))` induced by a morphism of schemes
`f : X ⟶ S`. An automorphism `σ` of `F_x̄` acts on `F_{f(x̄)}(Y) = Hom_S(f(x̄), Y)` through the
bijection `Hom_S(f(x̄), Y) ≅ Hom_X(x̄, Y ×_S X) = F_x̄(f* Y)`. In the homotopy exact sequence it
gives both `π₁(X_K̄) → π₁(X)` (for `f` the projection `X_K̄ ⟶ X`) and `π₁(X) → Gal(K̄/K)` (for
`f` the structure morphism `X ⟶ Spec K`). The target point is `f(x̄) = x̄ ≫ f` on the nose.
Identity and composition hold for the base points by `rfl` (`x̄.map (𝟙 X) = x̄` and
`x̄.map (f ≫ g) = (x̄.map f).map g`), so functoriality needs no transport. Only the splitting
`(x̄.map s).map p = x̄` along a section (`s ≫ p = 𝟙`) is propositional and needs one.
See more: Simpson, Higgs bundles and local systems, §4, unnumbered (prose), p. 54.
Catalogue: rt-def-homotopy-exact-sequence-algebraic-fundamental-group. -/
def map (f : X ⟶ S) (x : X.GeometricPoint) :
    EtaleFundamentalGroup X x →* EtaleFundamentalGroup S (x.map f) :=
  (Functor.isoWhiskerLeft (MorphismProperty.Over.forget _ ⊤ S)
      ((Over.mapPullbackAdj f).compCoyonedaIso.app (op (Over.mk x.hom))).symm :
        MorphismProperty.Over.pullback (@IsFinite ⊓ @Etale) ⊤ f ⋙ FiniteEtale.fiberFunctor x ≅
          FiniteEtale.fiberFunctor (x.map f)).conjAut.toMonoidHom.comp
    (((Functor.whiskeringLeft _ _ (Type u)).obj
      (MorphismProperty.Over.pullback (@IsFinite ⊓ @Etale) ⊤ f)).mapAut
        (FiniteEtale.fiberFunctor x))

/-- The action of `Gal(K̄/K) = π₁(Spec K, t̄)` on the geometric part of `π₁(X)` determined by a
`K`-rational point. Let `p : X ⟶ Spec K` be the structure morphism and `s` a section of it (a
`K`-point). The group `π₁(Spec K, t̄)` acts on `ker (p_* : π₁(X, s(t̄)) → π₁(Spec K, p(s(t̄))))`,
the image of `π₁(X_K̄)`, by `σ • k = s_*(σ) k s_*(σ)⁻¹`.
See more: Simpson, Higgs bundles and local systems, §4, unnumbered (prose), p. 54.
Catalogue: rt-def-homotopy-exact-sequence-algebraic-fundamental-group. -/
def galoisAction {K : Type u} [Field K] (p : X ⟶ Spec (.of K)) (s : Spec (.of K) ⟶ X)
    (_hs : s ≫ p = 𝟙 _) (t : (Spec (.of K)).GeometricPoint) :
    EtaleFundamentalGroup (Spec (.of K)) t →* MulAut (map p (t.map s)).ker :=
  MulAut.conjNormal.comp (map s t)

end AlgebraicGeometry.Scheme.EtaleFundamentalGroup

end

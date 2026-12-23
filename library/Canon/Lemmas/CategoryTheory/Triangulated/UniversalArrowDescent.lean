import Canon.Lemmas.CategoryTheory.Triangulated.ConservativeLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Descent of universal arrows kept by a square of exact functors

In a square `e : G ⋙ v ≅ u ⋙ G'` of exact functors in which `v` and `u` preserve coproducts, the
universal arrows for `G` are pushed to universal arrows for `G'` as soon as this holds for the
composites of `G` with a jointly conservative family of exact right adjoints which preserve
coproducts and whose own universal arrows are pushed: the mate is a transformation of exact
functors, and no compatibility with the shifts is needed.  With `LeftAdjointDescent` this
descends “pullback has a left adjoint that commutes with change of base” along covers by maps
which have it.

## Main results

* `CategoryTheory.Adjunction.isUniversalArrowTo_map_of_compact_generators`: the criterion on
  compact generators.
* `CategoryTheory.Adjunction.isUniversalArrowTo_map_of_descent`: descent along a conservative
  family of right adjoints.
* `CategoryTheory.Adjunction.isUniversalArrowTo_map_of_factors`: descent along strict
  jointly conservative factorisations.
-/

universe w

namespace CategoryTheory.Adjunction

open Limits Pretriangulated Triangulated

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [HasShift C ℤ] [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [CategoryTheory.IsTriangulated C]
  [HasShift D ℤ] [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]
  [HasShift C' ℤ] [HasZeroObject C'] [Preadditive C'] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [Pretriangulated C']
  [HasShift D' ℤ] [HasZeroObject D'] [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D']
  [HasCoproducts.{w} C]
  {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) {L' : C' ⥤ D'} {G' : D' ⥤ C'} (adj' : L' ⊣ G')
  [G.CommShift ℤ] [G.IsTriangulated] [G'.CommShift ℤ] [G'.IsTriangulated]
  {v : C ⥤ C'} {u : D ⥤ D'} [v.CommShift ℤ] [v.IsTriangulated] [u.CommShift ℤ] [u.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) v]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) u]
  {A : Type w} {B B' : A → Type*} [∀ a, Category (B a)] [∀ a, Category (B' a)]
  [∀ a, Preadditive (B a)] [∀ a, HasZeroObject (B a)] [∀ a, HasShift (B a) ℤ]
  [∀ a (n : ℤ), (shiftFunctor (B a) n).Additive] [∀ a, Pretriangulated (B a)]

include adj adj' in
/-- Descent: let `R a` be a jointly conservative family of exact coproduct preserving right
adjoints out of `C`, each in a square with a right adjoint out of `C'`.  If these squares and
their composites with the square of `G` push universal arrows to universal arrows, then so does
the square of `G`. -/
theorem isUniversalArrowTo_map_of_descent (e : G ⋙ v ≅ u ⋙ G') {LR : ∀ a, B a ⥤ C}
    {R : ∀ a, C ⥤ B a} {R' : ∀ a, C' ⥤ B' a} {w : ∀ a, B a ⥤ B' a}
    (adjR : ∀ a, LR a ⊣ R a) (eR : ∀ a, R a ⋙ w a ≅ v ⋙ R' a)
    [∀ a, (R a).CommShift ℤ] [∀ a, (R a).IsTriangulated]
    [∀ a, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (R a)]
    (hR : ∀ X : C, (∀ a, IsZero ((R a).obj X)) → IsZero X)
    (hσ : ∀ a (X : B a) (M : C) (σ : X ⟶ (R a).obj M), (R a).IsUniversalArrowTo σ →
      (R' a).IsUniversalArrowTo ((w a).map σ ≫ (eR a).hom.app M))
    (hζ : ∀ a (X : B a) (N : D) (ζ : X ⟶ (R a).obj (G.obj N)),
      (G ⋙ R a).IsUniversalArrowTo ζ → (G' ⋙ R' a).IsUniversalArrowTo
        ((w a).map ζ ≫ (eR a).hom.app (G.obj N) ≫ (R' a).map (e.hom.app N)))
    {M : C} {N : D} {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η) :
    G'.IsUniversalArrowTo (v.map η ≫ e.hom.app N) := by
  let := adj.leftAdjointCommShift ℤ
  let := adj'.leftAdjointCommShift ℤ
  let := fun a => (adjR a).leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj'.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have := adj'.isTriangulated_leftAdjoint
  have := adj.isLeftAdjoint
  have := adj'.isLeftAdjoint
  let τ : v ⋙ L' ⟶ L ⋙ u := ((mateEquiv adj adj').symm (TwoSquare.mk _ _ _ _ e.hom)).natTrans
  have := fun J : Type w => τ.isClosedUnderColimitsOfShape_shiftInvertible (Discrete J)
  have hL : ∀ a (Y : B a), IsIso (τ.app ((LR a).obj Y)) := fun a Y =>
    (adj.isIso_mate_app_iff adj' e _).2 fun N η hη => by
      have hσu : (R a).IsUniversalArrowTo ((adjR a).unit.app Y) :=
        (adjR a).isUniversalArrowTo_unit Y
      exact (Functor.IsUniversalArrowTo.comp_square e (eR a) (hσ a Y _ _ hσu)).1
        (hζ a Y N _ ((Functor.IsUniversalArrowTo.comp_iff hσu η).2 hη))
  have h := CompactLocalizing.prop_of_conservative R τ.shiftInvertible adjR hR
    (fun a X n => (NatTrans.isIso_app_iff_of_iso τ (((LR a).commShiftIso n).app _)).1 (hL a _))
    M 0
  exact (adj.isIso_mate_app_iff adj' e M).1
    ((NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero C ℤ).app M)).1 h) N η hη

include adj adj' in
/-- Descent along jointly conservative exact right adjoints `R a` in strictly commuting squares:
if each `R a` and the composite `G₀ a` of `G` with it push a universal arrow out of each object
to a universal arrow, then `G` pushes all universal arrows to universal arrows. -/
theorem isUniversalArrowTo_map_of_factors (e : G ⋙ v = u ⋙ G') {R : ∀ a, C ⥤ B a}
    {R' : ∀ a, C' ⥤ B' a} {w' : ∀ a, B a ⥤ B' a} [∀ a, (R a).IsRightAdjoint]
    [∀ a, (R a).CommShift ℤ] [∀ a, (R a).IsTriangulated]
    [∀ a, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (R a)]
    {G₀ : ∀ a, D ⥤ B a} {G₀' : ∀ a, D' ⥤ B' a} (h₀ : ∀ a, G₀ a = G ⋙ R a)
    (h₀' : ∀ a, G₀' a = G' ⋙ R' a) (eR : ∀ a, R a ⋙ w' a = v ⋙ R' a)
    (e₀ : ∀ a, G₀ a ⋙ w' a = u ⋙ G₀' a)
    (hR : ∀ X : C, (∀ a, IsZero ((R a).obj X)) → IsZero X)
    (hσ : ∀ a (X : B a), ∃ (M : C) (σ : X ⟶ (R a).obj M), (R a).IsUniversalArrowTo σ ∧
      (R' a).IsUniversalArrowTo ((w' a).map σ ≫ eqToHom (Functor.congr_obj (eR a) M)))
    (hζ : ∀ a (X : B a), ∃ (N : D) (η : X ⟶ (G₀ a).obj N),
      (G₀ a).IsUniversalArrowTo η ∧
        (G₀' a).IsUniversalArrowTo ((w' a).map η ≫ eqToHom (Functor.congr_obj (e₀ a) N)))
    {M : C} {N : D} {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η) :
    G'.IsUniversalArrowTo (v.map η ≫ eqToHom (Functor.congr_obj e N)) := by
  refine (Functor.IsUniversalArrowTo.map_eqToIso_iff e η).1
    (adj.isUniversalArrowTo_map_of_descent.{w} adj' (eqToIso e)
      (fun a => Adjunction.ofIsRightAdjoint (R a)) (fun a => eqToIso (eR a))
      hR (fun a X P σ hσu => ?_) (fun a X N ζ hζu => ?_) hη)
  · obtain ⟨P₀, σ₀, hσ₀, hk⟩ := hσ a X
    exact (Functor.IsUniversalArrowTo.map_eqToIso_iff (eR a) σ).2
      (Functor.IsUniversalArrowTo.map_of_unique (eR a) hσ₀ hσu hk)
  · obtain ⟨N₀, η₀, hη₀, hk⟩ := hζ a X
    exact Functor.IsUniversalArrowTo.map_paste (h₀ a) (h₀' a) e (eR a) (e₀ a) hζu fun η' hη' =>
      Functor.IsUniversalArrowTo.map_of_unique (e₀ a) hη₀ hη' hk

omit [∀ a, Category (B' a)] [∀ a, Preadditive (B a)] [∀ a, HasZeroObject (B a)]
  [∀ a, HasShift (B a) ℤ] [∀ a (n : ℤ), (shiftFunctor (B a) n).Additive]
  [∀ a, Pretriangulated (B a)] in
include adj adj' in
/-- A square of exact, coproduct preserving changes of base pushes all universal arrows to
universal arrows as soon as it does so out of the shifts of compact generators. -/
theorem isUniversalArrowTo_map_of_compact_generators [LocallySmall.{w} C] (e : G ⋙ v ≅ u ⋙ G')
    {ι : Type w} (S : ι → C)
    (hc : ∀ (i : ι) (n : ℤ), CompactLocalizing.finitelySupported.{w} C ((S i)⟦n⟧))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hS : ∀ (i : ι) (n : ℤ) (N : D) (η : (S i)⟦n⟧ ⟶ G.obj N), G.IsUniversalArrowTo η →
      G'.IsUniversalArrowTo (v.map η ≫ e.hom.app N))
    {M : C} {N : D} {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η) :
    G'.IsUniversalArrowTo (v.map η ≫ e.hom.app N) := by
  let := adj.leftAdjointCommShift ℤ
  let := adj'.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj'.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have := adj'.isTriangulated_leftAdjoint
  have := adj.isLeftAdjoint
  have := adj'.isLeftAdjoint
  let τ : v ⋙ L' ⟶ L ⋙ u := ((mateEquiv adj adj').symm (TwoSquare.mk _ _ _ _ e.hom)).natTrans
  exact (adj.isIso_mate_app_iff adj' e M).1
    (NatTrans.isIso_app_of_compact_generators τ S hc hgen
      (fun i n => (adj.isIso_mate_app_iff adj' e _).2 (hS i n)) M) N η hη

end CategoryTheory.Adjunction

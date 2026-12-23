import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Points
import Canon.Lemmas.ComplementaryLemmas.TwoFiberProduct.Cartesian
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.GuitartExact.KanExtension

/-!
# Direct images with compact support along faithful functors of groupoids

The left Kan extension of functors to vector spaces along a faithful functor of groupoids is a
direct sum over the fibres. So it is exact and induces a direct image with compact support on
derived categories, which commutes with base change.
-/

open CategoryTheory Limits

universe w w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

open TwoFiberProduct

/-- A groupoid with at most one map between any two objects is equivalent to a discrete category. -/
lemma isEquivalence_out (J : Type w) [SmallCategory J] [IsGroupoid J] [Quiver.IsThin J] :
    (Discrete.functor (Quotient.out : Quotient (isIsomorphicSetoid J) → J)).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun {q q'} f => by
    obtain ⟨q⟩ := q
    obtain ⟨q'⟩ := q'
    obtain rfl : q = q' := by
      rw [← q.out_eq, ← q'.out_eq]
      exact Quotient.sound ⟨asIso f⟩
    exact ⟨𝟙 _, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun j => ⟨⟨Quotient.mk _ j⟩, Quotient.mk_out (s := isIsomorphicSetoid J) j⟩⟩

/-- The left Kan extension along a faithful functor of groupoids is exact: its values are direct
sums over the fibres. -/
lemma preservesFiniteLimits_lan_of_faithful (k : Type w) [Field k] {X Y : Cat.{w, w}} [IsGroupoid X]
    [IsGroupoid Y] (φ : X ⥤ Y) [φ.Faithful] :
    PreservesFiniteLimits (φ.lan : (X ⥤ ModuleCat.{w} k) ⥤ _) :=
  preservesFiniteLimits_of_evaluation _ fun y => by
    have : Quiver.IsThin (CostructuredArrow φ y) := fun a b => ⟨fun f g =>
      CostructuredArrow.hom_ext _ _ (φ.map_injective ((cancel_mono b.hom).1
        ((CostructuredArrow.w f).trans (CostructuredArrow.w g).symm)))⟩
    have : IsGroupoid (CostructuredArrow φ y) := ⟨fun f => by
      have : IsIso ((CostructuredArrow.proj φ y).map f) := IsGroupoid.all_isIso f.left
      exact isIso_of_reflects_iso f (CostructuredArrow.proj φ y)⟩
    have := isEquivalence_out (CostructuredArrow φ y)
    have := HasExactColimitsOfShape.of_domain_equivalence (ModuleCat.{w} k) (Discrete.functor
      (Quotient.out : Quotient (isIsomorphicSetoid (CostructuredArrow φ y)) → _)).asEquivalence
    exact ⟨fun J _ _ => preservesLimitsOfShape_of_natIso (lanEvaluationIsoColim _ φ y).symm⟩

section Squares

variable {𝒜 ℬ 𝒞 𝒲 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Category* 𝒲] {P : 𝒲 ⥤ 𝒜}
  {R : 𝒲 ⥤ 𝒞} {F : 𝒜 ⥤ ℬ} {G : 𝒞 ⥤ ℬ} {i : ∀ w, F.obj (P.obj w) ≅ G.obj (R.obj w)}
  (h : IsCatPullback P R F G i)

include h in
/-- The square of the groupoids of isomorphisms of a 2-pullback. -/
lemma isCatPullback_core :
    IsCatPullback P.core R.core F.core G.core fun w => Core.isoMk (i w.of) where
  nat m := Core.hom_ext (h.nat m.iso.hom)
  ext m m' h₁ h₂ := Core.hom_ext (h.ext _ _ (congrArg (fun u => u.iso.hom) h₁)
    (congrArg (fun u => u.iso.hom) h₂))
  lift {w w'} φ ψ e := by
    obtain ⟨m, h₁, h₂⟩ := h.exists_iso φ.iso ψ.iso (congrArg (fun u => u.iso.hom) e)
    exact ⟨⟨m⟩, Core.hom_ext h₁, Core.hom_ext h₂⟩
  surj a c α := by
    obtain ⟨w, φ, ψ, e⟩ := h.surj a.of c.of α.hom.iso
    exact ⟨⟨w⟩, Core.isoMk φ, Core.isoMk ψ, Core.hom_ext e⟩

/-- The transformation of a 2-pullback. -/
abbrev square : TwoSquare P R F G :=
  .mk _ _ _ _ { app w := (i w).hom, naturality _ _ m := h.nat m }

/-- 2-pullbacks of groupoids are exact squares. -/
lemma guitartExact_square [IsGroupoid 𝒜] [IsGroupoid ℬ] [IsGroupoid 𝒞] :
    (square h).GuitartExact where
  isConnected_rightwards {a c} g := by
    have : Nonempty ((square h).StructuredArrowRightwards g) := by
      obtain ⟨w, φ, ψ, e⟩ := h.surj a c (asIso g)
      refine ⟨.mk _ _ w φ.inv ψ.hom ?_⟩
      change F.map φ.inv ≫ (i w).hom ≫ G.map ψ.hom = g
      rw [← e, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
      rfl
    refine zigzag_isConnected fun x y => ?_
    obtain ⟨w, a, b, hx, rfl⟩ := x.mk_surjective
    obtain ⟨w', a', b', hy, rfl⟩ := y.mk_surjective
    replace hx : F.map a ≫ (i w).hom ≫ G.map b = F.map a' ≫ (i w').hom ≫ G.map b' :=
      hx.trans hy.symm
    obtain ⟨m, h₁, h₂⟩ := h.lift (inv a ≫ a') (b ≫ inv b') (by
      rw [← cancel_epi (F.map a), ← F.map_comp_assoc, IsIso.hom_inv_id_assoc, G.map_comp,
        reassoc_of% hx, ← G.map_comp, IsIso.hom_inv_id, G.map_id, Category.comp_id])
    refine Zigzag.of_hom (StructuredArrow.homMk (CostructuredArrow.homMk m ?_)
      (CostructuredArrow.hom_ext _ _ ?_))
    · change R.map m ≫ b' = b
      rw [h₂, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · change a ≫ P.map m = a'
      rw [h₁, IsIso.hom_inv_id_assoc]

end Squares

variable (k : Type w) [Field k] [∀ X : Cat.{w, w}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)]
  {W X Y S : Cat.{w, w}} [IsGroupoid X] [IsGroupoid Y] [IsGroupoid S] {a : W ⥤ X} {b : W ⥤ Y}
  {f : X ⥤ S} {g : Y ⥤ S} {i : ∀ w, f.obj (a.obj w) ≅ g.obj (b.obj w)}
  [PreservesFiniteLimits (f.lan : (X ⥤ ModuleCat.{w} k) ⥤ _)]
  [PreservesFiniteLimits (b.lan : (W ⥤ ModuleCat.{w} k) ⥤ _)]

/-- **Base change** for a 2-pullback of groupoids. -/
def baseChange (h : IsCatPullback a b f g i) :
    lowerShriek k f ⋙ restrict k g ≅ restrict k a ⋙ lowerShriek k b :=
  have := guitartExact_square h
  (Functor.mapDerivedComp _ _).symm ≪≫
    NatIso.mapDerived (asIso (square h).lanBaseChange).symm ≪≫ Functor.mapDerivedComp _ _

end ComplementaryLemmas.DerivedFunctors

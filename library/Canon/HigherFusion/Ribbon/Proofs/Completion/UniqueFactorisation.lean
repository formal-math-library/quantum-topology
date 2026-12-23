import Canon.HigherFusion.Ribbon.Proofs.Completion.Transport
import Canon.HigherFusion.Ribbon.Proofs.FramedRestriction
import Canon.Lemmas.HigherFusion.CoproductWeakEquivalence
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Left Kan extensions along functors with unique factorisations

When every arrow out of `d` factors uniquely through chosen arrows, the elements over `d` of a
left Kan extension are those of the values at the chosen objects.  So an extension along a functor
with such choices everywhere keeps monomorphisms and levelwise weak equivalences.

## Main results

* `StatementNotions.RibbonCompletion.bijective_lanElement`
* `StatementNotions.RibbonCompletion.isInjectivelyFibrant_comp_of_factorisation`
-/

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace StatementNotions.RibbonCompletion

variable {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) {d : D} {ι : Type}
  {c : ι → C} (r : ∀ i, d ⟶ F.obj (c i))

/-- The arrows chosen out of `d` factor every arrow in exactly one way. -/
def HasUniqueFactorisations : Prop :=
  ∀ (c' : C) (f : d ⟶ F.obj c'), ∃! p : Σ i, c i ⟶ c', r p.1 ≫ F.map p.2 = f

variable {F r}

/-- The summand of a chosen arrow in the value of a left Kan extension. -/
abbrev lanInjection (X : Cᵒᵖ ⥤ SSet.{0}) (i : ι) :
    X.obj (op (c i)) ⟶ (F.op.lan.obj X).obj (op d) :=
  (F.op.lanUnit.app X).app (op (c i)) ≫ (F.op.lan.obj X).map (r i).op

/-- The value of a left Kan extension is the coproduct over the chosen arrows. -/
def isColimitLanCofan (h : HasUniqueFactorisations F r) (X : Cᵒᵖ ⥤ SSet.{0}) :
    IsColimit (Cofan.mk ((F.op.lan.obj X).obj (op d)) (lanInjection (r := r) X)) :=
  HigherFusion.Ribbon.isColimit_of_unique_factorisation _
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
      (F.op.lan.obj X) (F.op.lanUnit.app X) _) fun {_} f => h _ f

/-- **The elements of a left Kan extension are those at the chosen objects.** -/
theorem bijective_lanElement (h : HasUniqueFactorisations F r) (X : Cᵒᵖ ⥤ SSet.{0})
    (L : SimplexCategoryᵒᵖ) :
    Function.Bijective fun p : Σ i, (X.obj (op (c i))).obj L =>
      (lanInjection (r := r) X p.1).app L p.2 :=
  (Cofan.nonempty_isColimit_iff_bijective_fromSigma _).1
    ⟨isColimitCofanMkObjOfIsColimit ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj L) _ _
      (isColimitLanCofan h X)⟩

/-- The summands are natural in the diagram. -/
theorem lanInjection_map {X X' : Cᵒᵖ ⥤ SSet.{0}} (φ : X ⟶ X') (i : ι) :
    lanInjection (r := r) X i ≫ (F.op.lan.map φ).app (op d) =
      φ.app (op (c i)) ≫ lanInjection (r := r) X' i := by
  have hu : (F.op.lanUnit.app X).app (op (c i)) ≫ (F.op.lan.map φ).app (op (F.obj (c i))) =
      φ.app (op (c i)) ≫ (F.op.lanUnit.app X').app (op (c i)) :=
    (NatTrans.congr_app (F.op.lanUnit.naturality φ) (op (c i))).symm
  rw [Category.assoc, (F.op.lan.map φ).naturality, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) hu

/-- Restriction along a functor with unique factorisations everywhere keeps injective fibrancy. -/
theorem isInjectivelyFibrant_comp_of_factorisation
    (h : ∀ d : D, ∃ (ι : Type) (c : ι → C) (r : ∀ i, d ⟶ F.obj (c i)),
      HasUniqueFactorisations F r)
    {Z : Dᵒᵖ ⥤ SSet.{0}} (hZ : Canon.IsInjectivelyFibrant Z) :
    Canon.IsInjectivelyFibrant (F.op ⋙ Z) := by
  refine HigherFusion.isInjectivelyFibrant_comp F.op (F.op.lanAdjunction _) ?_ ?_ hZ
  · intro A B f hf
    refine (NatTrans.mono_iff_mono_app _).2 fun j => (NatTrans.mono_iff_mono_app _).2 fun L =>
      (mono_iff_injective _).2 ?_
    obtain ⟨ι, c, r, hr⟩ := h j.unop
    intro a b hab
    obtain ⟨⟨i, x⟩, rfl⟩ := (bijective_lanElement hr A L).2 a
    obtain ⟨⟨i', y⟩, rfl⟩ := (bijective_lanElement hr A L).2 b
    have e := fun i x => ConcreteCategory.congr_hom
      (NatTrans.congr_app (lanInjection_map (r := r) f i) L) x
    have h' := (bijective_lanElement hr B L).1
      (a₁ := ⟨i, (f.app (op (c i))).app L x⟩) (a₂ := ⟨i', (f.app (op (c i'))).app L y⟩)
      ((e i x).symm.trans (hab.trans (e i' y)))
    obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 h'
    have hfi : Function.Injective ((f.app (op (c i))).app L) :=
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
        ((NatTrans.mono_iff_mono_app _).1 hf _) L)
    rw [hfi (eq_of_heq h'')]
  · intro A B f hf j
    obtain ⟨ι, c, r, hr⟩ := h j.unop
    refine (HigherCat.Bridge.isWeakEquivalence_iff _).2 (HigherFusion.isWeakEquivalence_of_cofan
      (isColimitLanCofan hr A) (isColimitLanCofan hr B) _ (g := fun i => f.app (op (c i)))
      (fun i => lanInjection_map f i) fun i => (HigherCat.Bridge.isWeakEquivalence_iff _).1 (hf _))

end StatementNotions.RibbonCompletion

end

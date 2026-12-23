/-
The generator of the quotient by (f) and (n) is a factorizable anomaly-free BP Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.Lemmas.CategoryTheory.BPHopf.Transfer

/-!
# The image of the generating BP Hopf algebra in the quotient by (f) and (n)

A braided monoidal functor that identifies both sides of `(f)`, and both sides of `(n)`, for a BP
Hopf algebra carries it to a factorizable, anomaly-free one.  The quotient functor does so for the
generating BP Hopf algebra.

## Main results

* `CategoryTheory.BPHopfObj.exists_isMappedTo_factorizable`: the general statement.
* `CategoryTheory.FreeFactorizableBPHopfCat.exists_factorizable_bpHopfObj`: the generator of the
  quotient is a factorizable, anomaly-free BP Hopf algebra to which the quotient functor carries
  the generating one.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]

open BPHopfObj.Transfer in
/-- A functor that identifies the sides of `(f)` and of `(n)` has a factorizable, anomaly-free
image. -/
theorem BPHopfObj.exists_isMappedTo_factorizable (F : C ⥤ D) [F.Braided] {X : C}
    (H : BPHopfObj X)
    (hf : F.map (H.copairing ≫ H.integral ▷ X ≫ (λ_ X).hom) = F.map H.cointegral)
    (hn : F.map (H.hopf.toBimonObj.toMonObj.one ≫ H.ribbon.hom ≫ H.integral) =
      F.map (𝟙 (𝟙_ C))) :
    ∃ K : BPHopfObj (F.obj X), K.IsFactorizable ∧ K.IsAnomalyFree ∧ H.IsMappedTo F K := by
  let e : F.obj X ≅ F.obj X := Iso.refl _
  obtain ⟨K, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉⟩ := exists_image F H e
  let := H.hopf
  let := K.hopf
  have key : ∀ {A B : C} {A' B' : D} (a : F.obj A ≅ A') (b : F.obj B ≅ B') {f f' : A ⟶ B}
      {g g' : A' ⟶ B'}, Sq F a b f g → Sq F a b f' g' → F.map f = F.map f' → g = g' :=
    by intro A B A' B' a b f f' g g' h h' q; exact (cancel_epi a.hom).1 (by rw [← h, ← h', q])
  refine ⟨K, ?_, ?_, e, ?_⟩
  · refine key (unitIso F) e ?_ ?_ hf
    · refine Sq.comp F (b := tensorIso' F e e) (k₉ ▸ Sq.mk F _) (Sq.comp F ?_ (Sq.leftUnitor F))
      exact Sq.whiskerRight F (k₇ ▸ Sq.mk F _)
    · exact k₈ ▸ Sq.mk F _
  · refine key (unitIso F) (unitIso F) ?_ (Sq.id F) hn
    refine Sq.comp F (b := e) ?_ (Sq.comp F (b := e) (k₆ ▸ Sq.mk F _) (k₇ ▸ Sq.mk F _))
    exact k₂ ▸ Sq.mk F _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉] <;>
      simp [tr, tensorIso', unitIso, e]

open FreeBPHopfCat PROB.Presented in
/-- The generator of the quotient is a factorizable, anomaly-free BP Hopf algebra, and the
quotient functor carries the generating BP Hopf algebra to it. -/
theorem FreeFactorizableBPHopfCat.exists_factorizable_bpHopfObj :
    ∃ K : BPHopfObj FreeFactorizableBPHopfCat.gen, K.IsFactorizable ∧ K.IsAnomalyFree ∧
      FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K := by
  refine BPHopfObj.exists_isMappedTo_factorizable _ _ ?_ ?_
  · have h : bpHopfObj.copairing ≫ bpHopfObj.integral ▷ FreeBPHopfCat.gen ≫
        (λ_ FreeBPHopfCat.gen).hom = homMk (ww.comp (lamw.tensor iw)) := by
      rw [PROB.Presented.leftUnitor_eq]
      simp only [eqToIso.hom, eqToHom_refl]
      erw [Category.comp_id]
      rfl
    rw [h]
    exact CategoryTheory.Quotient.sound _ (.of .factorizable)
  · exact CategoryTheory.Quotient.sound _ (.of .anomalyFree)

end CategoryTheory

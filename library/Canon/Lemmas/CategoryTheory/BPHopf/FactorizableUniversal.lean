/-
The universal property of the free category on a factorizable anomaly-free BP Hopf algebra.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.Universal

/-!
# The universal property of the quotient by `(f)` and `(n)`

A braided monoidal functor that carries the generating BP Hopf algebra to a factorizable,
anomaly-free one gives both sides of `(f)`, and of `(n)`, one image.  So it factors through the
quotient by the monoidal congruence which they generate, as a braided monoidal functor.

## Main results

* `CategoryTheory.FreeFactorizableBPHopfCat.exists_isMappedTo`: the functor exists.
* `CategoryTheory.FreeFactorizableBPHopfCat.exists_iso_of_isMappedTo`: its uniqueness.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory

open PROB PROB.Presented FreeBPHopfCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

namespace BPHopfObj

/-- A factorizable, anomaly-free BP Hopf algebra satisfies the relations `(f)` and `(n)` and
their whiskerings. -/
theorem map_whiskerClosure (H : BPHopfObj X) (hf : H.IsFactorizable) (hn : H.IsAnomalyFree)
    {A B : FreeBPHopfCat} {f g : A ⟶ B}
    (h : HomRel.WhiskerClosure FactorizableRelation f g) :
    (liftOfInterp H.interp_relation).map f = (liftOfInterp H.interp_relation).map g := by
  induction h with
  | of h =>
    let := H.hopf
    cases h with
    | factorizable =>
      change Word.interp X H.opInterp (ww.comp (lamw.tensor iw)) = Word.interp X H.opInterp Lamw
      have e : Word.interp X H.opInterp (ww.comp (lamw.tensor iw)) =
          (H.copairing ≫ H.integral ▷ X ≫ (λ_ X).hom) ≫ (λ_ X).inv := by
        simp only [Word.interp, opInterp, tpowAdd, tpow, Iso.trans_hom, Iso.trans_inv,
          Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv]
        monoidal
      rw [e, show H.copairing ≫ H.integral ▷ X ≫ (λ_ X).hom = H.cointegral from hf]
      rfl
    | anomalyFree =>
      change Word.interp X H.opInterp (ηw.comp (vw.comp lamw)) = 𝟙 (𝟙_ C)
      have e : Word.interp X H.opInterp (ηw.comp (vw.comp lamw)) =
          η[X] ≫ H.ribbon.hom ≫ H.integral := by
        simp [Word.interp, opInterp]
      exact e.trans hn
  | whiskerLeft Z _ ih => rw [Functor.Monoidal.map_whiskerLeft, ih,
      ← Functor.Monoidal.map_whiskerLeft]
  | whiskerRight Z _ ih => rw [Functor.Monoidal.map_whiskerRight, ih,
      ← Functor.Monoidal.map_whiskerRight]

end BPHopfObj

namespace FreeFactorizableBPHopfCat

/-- **The universal property.**  Every factorizable, anomaly-free BP Hopf algebra is the image of
the generating one under a braided monoidal functor that factors through the quotient. -/
theorem exists_isMappedTo (H : BPHopfObj X) (hf : H.IsFactorizable) (hn : H.IsAnomalyFree) :
    ∃ (Ψ : FreeFactorizableBPHopfCat ⥤ C) (_ : Ψ.Braided),
      BPHopfObj.IsMappedTo (quotientFunctor ⋙ Ψ) FreeBPHopfCat.bpHopfObj H := by
  let Φ := liftOfInterp H.interp_relation
  let Ψ : FreeFactorizableBPHopfCat ⥤ C := CategoryTheory.Quotient.lift _ Φ
    fun _ _ _ _ h => H.map_whiskerClosure hf hn h
  let : Ψ.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso Φ
      μIso := fun Y Z => Functor.Monoidal.μIso Φ Y.as Z.as
      μIso_hom_natural_left := fun f Z => by
        obtain ⟨f, rfl⟩ := Quot.exists_rep f
        exact Functor.LaxMonoidal.μ_natural_left Φ f Z.as
      μIso_hom_natural_right := fun Z f => by
        obtain ⟨f, rfl⟩ := Quot.exists_rep f
        exact Functor.LaxMonoidal.μ_natural_right Φ Z.as f
      associativity := fun Y₁ Y₂ Y₃ => Functor.LaxMonoidal.associativity Φ Y₁.as Y₂.as Y₃.as
      left_unitality := fun Y => Functor.LaxMonoidal.left_unitality Φ Y.as
      right_unitality := fun Y => Functor.LaxMonoidal.right_unitality Φ Y.as }
  let hb : Ψ.Braided := { braided := fun Y Z => Functor.LaxBraided.braided (F := Φ) Y.as Z.as }
  refine ⟨Ψ, hb, ?_⟩
  obtain ⟨e, hm, hu, hc, hco, hS, hv, hl, hL, hw⟩ := H.isMappedTo_liftOfInterp
  have hμ : ∀ Y Z : FreeBPHopfCat, Functor.LaxMonoidal.μ (quotientFunctor ⋙ Ψ) Y Z =
      Functor.LaxMonoidal.μ Φ Y Z := fun Y Z =>
    (congrArg (Functor.LaxMonoidal.μ Φ Y Z ≫ ·) (Φ.map_id _)).trans (Category.comp_id _)
  have hε : Functor.LaxMonoidal.ε (quotientFunctor ⋙ Ψ) = Functor.LaxMonoidal.ε Φ :=
    (congrArg (Functor.LaxMonoidal.ε Φ ≫ ·) (Φ.map_id _)).trans (Category.comp_id _)
  have hδ : ∀ Y Z : FreeBPHopfCat, Functor.OplaxMonoidal.δ (quotientFunctor ⋙ Ψ) Y Z =
      Functor.OplaxMonoidal.δ Φ Y Z := fun Y Z =>
    (congrArg (· ≫ Functor.OplaxMonoidal.δ Φ Y Z) (Φ.map_id _)).trans (Category.id_comp _)
  have hη : Functor.OplaxMonoidal.η (quotientFunctor ⋙ Ψ) = Functor.OplaxMonoidal.η Φ :=
    (congrArg (· ≫ Functor.OplaxMonoidal.η Φ) (Φ.map_id _)).trans (Category.id_comp _)
  refine ⟨e, ?_, ?_, ?_, ?_, hS, hv, ?_, ?_, ?_⟩
  · rw [hμ]; exact hm
  · rw [hε]; exact hu
  · rw [hδ]; exact hc
  · rw [hη]; exact hco
  · rw [hη]; exact hl
  · rw [hε]; exact hL
  · rw [hε, hδ]; exact hw

/-- **The universal property, uniqueness.**  Two braided monoidal functors from the quotient that
carry the generating BP Hopf algebra to the same one are monoidally isomorphic. -/
theorem exists_iso_of_isMappedTo (H : BPHopfObj X) (Φ Ψ : FreeFactorizableBPHopfCat ⥤ C)
    [Φ.Braided] [Ψ.Braided]
    (hΦ : BPHopfObj.IsMappedTo (quotientFunctor ⋙ Φ) FreeBPHopfCat.bpHopfObj H)
    (hΨ : BPHopfObj.IsMappedTo (quotientFunctor ⋙ Ψ) FreeBPHopfCat.bpHopfObj H) :
    ∃ φ : Φ ≅ Ψ, NatTrans.IsMonoidal φ.hom := by
  obtain ⟨φ, hφ⟩ := FreeBPHopfCat.exists_iso_of_isMappedTo H _ _ hΦ hΨ
  have hμ (F : FreeFactorizableBPHopfCat ⥤ C) [F.Braided] (Y Z : FreeBPHopfCat) :
      Functor.LaxMonoidal.μ (quotientFunctor ⋙ F) Y Z =
        Functor.LaxMonoidal.μ F (quotientFunctor.obj Y) (quotientFunctor.obj Z) :=
    (congrArg (Functor.LaxMonoidal.μ F _ _ ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  have hε (F : FreeFactorizableBPHopfCat ⥤ C) [F.Braided] :
      Functor.LaxMonoidal.ε (quotientFunctor ⋙ F) = Functor.LaxMonoidal.ε F :=
    (congrArg (Functor.LaxMonoidal.ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  refine ⟨CategoryTheory.Quotient.natIsoLift _ φ, ⟨?_, fun Y Z => ?_⟩⟩
  · have h := hφ.unit
    rw [hε, hε] at h
    exact h
  · have h := hφ.tensor Y.as Z.as
    rw [hμ, hμ] at h
    exact h

end FreeFactorizableBPHopfCat

end CategoryTheory

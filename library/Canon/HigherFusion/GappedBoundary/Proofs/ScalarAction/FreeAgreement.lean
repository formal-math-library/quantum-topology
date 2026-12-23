/-
Linear functors to labels that agree among 2-morphisms with free ends.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.FreeClass
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.LabelScalars
import Canon.Lemmas.HigherFusion.GappedBoundary.SimpleCounting

/-!
# Agreement with free ends

Let `F` be a homogeneous functor from a finite semisimple category to the endomorphisms of a
semisimple bimodule category out of vector spaces and `L` a linear one, and let them have, value
by value, one class of 2-morphisms with free ends. Then `F` is linear, and one equivalence of
the endomorphisms, which keeps the products with endomorphisms of the unit and is conjugation on
classes, carries `F` to `L`.

* `HigherFusion.exists_equivalence_of_freeAgreement`: the statement.
-/

open CategoryTheory Simplicial HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory (threeFunctor isEquivalence_threeFunctor)
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  {D : FinTensorCat.{0, 0, 1} ℂ} {N : FinBimodCat ℂ (FinTensorCat.vect ℂ) D}

/-- An equivalence that carries a label to a label, read on labels. -/
theorem exists_equivalence_of_freeLabels {f g : N ⟶ N}
    (h : IsEquivalentObj ((oneHom (A.obj (1 : ℕ)) (P.obj _) (P.obj D)).curry _⦋1⦌)
      (objMap (homSpaceArrow _ (P.one N) (P.one N)) ((threeFunctor P N N).obj f).as)
      (objMap (homSpaceArrow _ (P.one N) (P.one N)) ((threeFunctor P N N).obj g).as)) :
    ∃ Θ : hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)) ⥤
        hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)),
      Θ.IsEquivalence ∧
        (∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) {l l'}
          (η θ : l ⟶ l'), IsUnitMultiple φ η θ → IsUnitMultiple φ (Θ.map η) (Θ.map θ)) ∧
        (labelFunctor P Θ).IsEquivalence ∧ Nonempty ((labelFunctor P Θ).obj f ≅ g) ∧
        ∃ u u' : hoCat.mk (P.one N) ⟶ hoCat.mk (P.one N), IsIso u ∧ IsIso u' ∧
          ∀ e, hoCat.homMk (Θ.obj e).as = u ≫ hoCat.homMk e.as ≫ u' := by
  obtain ⟨Θ, hΘ, ⟨e⟩, hm, hu⟩ := exists_equivalence_of_freeClass P.monoidal _ _ h
  have := isEquivalence_threeFunctor P N N
  exact ⟨Θ, hΘ, hm,
    inferInstanceAs (threeFunctor P N N ⋙ Θ ⋙ (threeFunctor P N N).inv).IsEquivalence,
    ⟨(threeFunctor P N N).inv.mapIso e ≪≫ (threeFunctor P N N).asEquivalence.unitIso.symm.app g⟩,
    hu⟩

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [IsFiniteAbelian ℂ C]
  [IsSemisimple C] [IsSemisimple D.carrier] [IsSemisimple N.carrier]

/-- **Agreement with free ends.** -/
theorem exists_equivalence_of_freeAgreement (F L : C ⥤ (N ⟶ N)) [L.Additive] [L.Linear ℂ]
    (hF : ∀ (z : ℂ) {X Y : C} (η : X ⟶ Y), F.map (z • η) = z • F.map η)
    (h : ∀ X, IsEquivalentObj ((oneHom (A.obj (1 : ℕ)) (P.obj _) (P.obj D)).curry _⦋1⦌)
      (objMap (homSpaceArrow _ (P.one N) (P.one N)) ((threeFunctor P N N).obj (F.obj X)).as)
      (objMap (homSpaceArrow _ (P.one N) (P.one N)) ((threeFunctor P N N).obj (L.obj X)).as)) :
    F.Additive ∧ F.Linear ℂ ∧
      ∃ Θ : hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)) ⥤
          hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)),
        Θ.IsEquivalence ∧
          (∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) {l l'}
            (η θ : l ⟶ l'), IsUnitMultiple φ η θ → IsUnitMultiple φ (Θ.map η) (Θ.map θ)) ∧
          (labelFunctor P Θ).IsEquivalence ∧ Nonempty (F ⋙ labelFunctor P Θ ≅ L) ∧
          ∃ u u' : hoCat.mk (P.one N) ⟶ hoCat.mk (P.one N), IsIso u ∧ IsIso u' ∧
            ∀ e, hoCat.homMk (Θ.obj e).as = u ≫ hoCat.homMk e.as ≫ u' := by
  obtain ⟨hf, hs, hb⟩ := isSemisimple_endomorphisms N
  have : Finite (TensorCat.SimpleClass (N ⟶ N)) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian ℂ _
  have : Fintype (TensorCat.SimpleClass (N ⟶ N)) := Fintype.ofFinite _
  have : Finite (TensorCat.SimpleClass C) := TensorCat.SimpleClass.finite_of_isFiniteAbelian ℂ _
  have : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  have hz : F.PreservesZeroMorphisms := ⟨fun X Y => by
    have := hF 0 (0 : X ⟶ Y)
    rwa [zero_smul, zero_smul] at this⟩
  have hadd : F.Additive := SimpleCounting.additive_of_equivalences ℂ F L fun X => by
    obtain ⟨Θ, -, -, hΘ, e, -⟩ := exists_equivalence_of_freeLabels P (h X)
    exact ⟨labelFunctor P Θ, hΘ, e⟩
  have hlin : F.Linear ℂ := ⟨fun {X Y} η z => hF z η⟩
  obtain ⟨X, hX⟩ := SimpleCounting.exists_testObject ℂ F L
  obtain ⟨Θ, hΘ, hm, hΘ', e, hu⟩ := exists_equivalence_of_freeLabels P (h X)
  refine ⟨hadd, hlin, Θ, hΘ, hm, hΘ', ?_, hu⟩
  obtain ⟨a, -⟩ := hf.abelian
  have : (labelFunctor P Θ).Additive := Functor.additive_of_preserves_binary_products _
  have : (labelFunctor P Θ).Linear ℂ := ⟨fun {X Y} η z => labelFunctor_map_smul P Θ hm z η⟩
  exact SimpleCounting.nonempty_iso_of_simples ℂ (F ⋙ labelFunctor P Θ) L fun s hs =>
    hX (labelFunctor P Θ) e s hs

end HigherFusion

end

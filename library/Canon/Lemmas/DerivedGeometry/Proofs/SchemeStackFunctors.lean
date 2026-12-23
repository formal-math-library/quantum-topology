import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.SchemeFibreFunctors
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelSegal
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial
import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence

/-!
# Derived functors on schemes as functors on their stacks

Let `Φ X` be symmetric monoidal equivalences from the derived categories of a family of schemes
to the quasi-coherent sheaves on prestacks `F X`, compatible with pullback.  Then `D(X)` is
equivalent to `QCoh (F X)`, derived pullback becomes pullback and derived tensoring with an
object becomes tensoring with its image.

## Main results

* `DerivedGeometry.exists_schemeStackEquivalences`: these equivalences.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {q : E ⟶ Scheme.operatorBase P} {L : nerve (Scheme.KFlatTuple P) ⟶ E}

/-- **Derived functors on schemes become those of their stacks.** -/
theorem exists_schemeStackEquivalences (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over S ⥤ Prestack k) (h : Scheme.IsDerivedQCohFamily P L q)
    (Φ : ∀ X : P.FullSubcategory, (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
      (Prestack.QCohTensor (F.obj X.obj) : SSet.{u + 1}))
    (hΦ : ∀ X, IsSymmetricMonoidal (Scheme.schemeFibreProj q X) ∧
      IsSymMonFunctor (Scheme.schemeFibreProj q X) (Prestack.qcohProj (F.obj X.obj)) (Φ X) ∧
      InfinityCat.IsEquivalence (Φ X))
    (hn : ∀ X Y (f : Y ⟶ X), (∃ G, Scheme.IsSymMonPullback q f G) ∧
      ∀ G, Scheme.IsSymMonPullback q f G →
        AreNaturallyEquivalentOver (Prestack.qcohProj (F.obj Y.obj)) (G ≫ Φ Y)
          (Φ X ≫ Prestack.pullback (F.map f.hom))) :
    ∃ u : ∀ X : P.FullSubcategory, (Scheme.familyValue q X : SSet.{u + 1}) ⟶
        (Prestack.QCoh (F.obj X.obj) : SSet.{u + 1}),
      (∀ X, InfinityCat.IsEquivalence (u X)) ∧
      (∀ X c, ∃ v : (Scheme.schemeFibre q X : SSet.{u + 1}) _⦋0⦌,
        v.1 = c.1 ∧ ((u X).app _ c).1 = (Φ X).app _ v) ∧
      (∀ {X Y : P.FullSubcategory} (f : Y ⟶ X) G, Scheme.IsFamilyPullback q f G →
        AreNaturallyEquivalent (G ≫ u Y)
          (u X ≫ Prestack.underlyingPullback (F.map f.hom))) ∧
      ∀ (X : P.FullSubcategory) Tq T c, Scheme.IsFamilyTensor q X Tq →
        (Prestack.qcohMonoidal hM (F.obj X.obj)).IsTensorProduct T →
        AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const c) ≫ Tq) ≫ u X)
          (u X ≫ lift (𝟙 _) (SSet.const ((u X).app _ c)) ≫ T) := by
  have hq := h.isCoCartesianFibration
  have := hq.1
  have := fun X => quasicategory_fibre q (Scheme.operatorBase.pt (P := P) X 1)
  have hQ := fun X => Prestack.isSymmetricMonoidal_qcohProj hM X
  have := fun X => (hQ X).isCoCartesianFibration.1
  have : ∀ X, Quasicategory (Prestack.QCoh (k := k) X : SSet.{u + 1}) :=
    fun X => quasicategory_fibre _ _
  choose j hj using fun X => Scheme.exists_schemeUnderlyingIso q X
  refine ⟨fun X => (j X).inv ≫ InfinityCat.underlyingMap (Φ X) (hΦ X).2.1.1, fun X => ?_, fun X c => ?_,
    fun {X Y} f G hG => ?_, fun X Tq T c hTq hT => ?_⟩
  · obtain ⟨hs, hm, he⟩ := hΦ X
    have := hs.isCoCartesianFibration.1
    have : Quasicategory (underlying (Scheme.schemeFibreProj q X) : SSet.{u + 1}) :=
      quasicategory_fibre _ _
    exact (isEquivalence_of_isIso (j X).inv).comp
      (he.isEquivalenceOver hs.isCoCartesianFibration (hQ _).isCoCartesianFibration
        hm.1).isEquivalence_underlyingMap
  · refine ⟨((j X).inv.app _ c).1, ?_, rfl⟩
    have e := congrArg (fun g => g.app (op ⦋0⦌) ((j X).inv.app _ c)) (hj X)
    exact (e.symm.trans (congrArg (fun g => ((g ≫ (Scheme.familyValue q X).ι).app (op ⦋0⦌) c))
      (j X).inv_hom_id))
  · obtain ⟨G', hG'⟩ := (hn X Y f).1
    have hG₂ := hG'.isDerivedPullback (hj X) (hj Y)
    have e₁ := (hG.areNaturallyEquivalent hq rfl hG₂).comp_right
      ((j Y).inv ≫ InfinityCat.underlyingMap (Φ Y) (hΦ Y).2.1.1)
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at e₁
    refine e₁.trans ?_
    have hA : (G' ≫ Φ Y) ≫ Prestack.qcohProj (F.obj Y.obj) = Scheme.schemeFibreProj q X := by
      rw [Category.assoc, (hΦ Y).2.1.1, hG'.1]
    have hB : (Φ X ≫ Prestack.pullback (F.map f.hom)) ≫ Prestack.qcohProj (F.obj Y.obj) =
        Scheme.schemeFibreProj q X := by
      rw [Category.assoc, Prestack.pullback_proj, (hΦ X).2.1.1]
    have e₂ := ((((hn X Y f).2 G' hG').fibreMap (hF := hA) (hG := hB) (NFin.pt 1))).comp_left
      (j X).inv
    have a₁ : fibreMap (G' ≫ Φ Y) hA (NFin.pt 1) =
        InfinityCat.underlyingMap G' hG'.1 ≫ InfinityCat.underlyingMap (Φ Y) (hΦ Y).2.1.1 := by
      rw [← cancel_mono (underlying (Prestack.qcohProj (F.obj Y.obj))).ι,
        Straightening.fibreMap_ι, Category.assoc, InfinityCat.underlyingMap_ι, InfinityCat.underlyingMap_ι_assoc]
    have a₂ : fibreMap (Φ X ≫ Prestack.pullback (F.map f.hom)) hB (NFin.pt 1) =
        InfinityCat.underlyingMap (Φ X) (hΦ X).2.1.1 ≫ Prestack.underlyingPullback (F.map f.hom) := by
      rw [← cancel_mono (underlying (Prestack.qcohProj (F.obj Y.obj))).ι,
        Straightening.fibreMap_ι, Category.assoc, Prestack.underlyingPullback,
        Subcomplex.lift_ι, InfinityCat.underlyingMap_ι_assoc]
    rw [a₁, a₂] at e₂
    simpa only [Category.assoc] using e₂
  · obtain ⟨hs, hm, -⟩ := hΦ X
    let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, Scheme.schemeFibreProj q X, hs⟩
    obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct C
    have e₀ : AreNaturallyEquivalent Tq (((j X).inv ⊗ₘ (j X).inv) ≫ T₀ ≫ (j X).hom) :=
      IsTransportTensor.areNaturallyEquivalent.{u, u + 1} hq (h.isEquivalence_lift_rho X) hTq
        (Scheme.isDerivedTensor_of_isTensorProduct (hj X) hq hs hT₀)
    have e₁ := (e₀.comp_left (lift (𝟙 _) (SSet.const c))).comp_right
      ((j X).inv ≫ InfinityCat.underlyingMap (Φ X) hm.1)
    simp only [Category.assoc, Iso.hom_inv_id_assoc, lift_map_assoc, Category.id_comp,
      SSet.const_comp] at e₁
    refine (by simpa only [Category.assoc] using e₁ : AreNaturallyEquivalent _ _).trans ?_
    have e₂ := Operators.areNaturallyEquivalent_lift_comp_tensor
      (C := C) (D := Prestack.qcohMonoidal hM (F.obj X.obj)) (f := Φ X) hm hT₀ hT
      (j X).inv (SSet.const ((j X).inv.app _ c))
    simp only [Category.assoc] at e₂
    refine AreNaturallyEquivalent.trans e₂.symm ?_
    rw [SSet.const_comp, ← Category.assoc ((j X).inv ≫ _), comp_lift, Category.comp_id,
      SSet.comp_const]
    exact areNaturallyEquivalent_refl _

end DerivedGeometry

end

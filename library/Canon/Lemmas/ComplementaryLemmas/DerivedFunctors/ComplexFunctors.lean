import Canon.Lemmas.Algebra.Homology.AcyclicAmplitude
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Counits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.DerivedSums

/-!
# Functors of derived categories that come from functors of complexes

Right derived functors and the functors of counits are induced by functors of complexes.
-/

open CategoryTheory Limits DerivedCategory

universe t w

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- A right derived functor is induced by a functor of complexes. -/
theorem exists_kInjectiveDerived_iso {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    [IsGrothendieckAbelian.{t} A] [(Qh (C := A)).IsLeftAdjoint] (F : A ⥤ B) [F.Additive] :
    ∃ ρ : CochainComplex A ℤ ⥤ CochainComplex B ℤ,
      Nonempty (ρ ⋙ Q ≅ Q ⋙ kInjectiveDerived F) := by
  obtain ⟨R, η, hη⟩ := CochainComplex.exists_functorial_kInjective_resolution.{t} A
  let a := Functor.whiskerRight η Q
  let b := Functor.whiskerLeft R (toKInjectiveDerived F)
  have (K : CochainComplex A ℤ) : IsIso (a.app K) := (isIso_Q_map_iff_quasiIso _ _).2 (hη K).2.1
  have (K : CochainComplex A ℤ) : IsIso (b.app K) :=
    have := (hη K).2.2.1
    isIso_toKInjectiveDerived_app_of_isKInjective F (R.obj K)
  have := NatIso.isIso_of_isIso_app a
  have := NatIso.isIso_of_isIso_app b
  exact ⟨R ⋙ F.mapHomologicalComplex _, ⟨asIso b ≪≫ Functor.isoWhiskerRight (asIso a).symm
    (kInjectiveDerived F)⟩⟩

variable {J : Type*} [Category* J] {E : J → Type*} [∀ j, Category* (E j)] [∀ j, Abelian (E j)]
  [∀ j, HasDerivedCategory.{w} (E j)] {L : ∀ j, E j ⥤ A} {R : ∀ j, A ⥤ E j} [∀ j, (L j).Additive]
  [∀ j, (R j).Additive] (adj : ∀ j, L j ⊣ R j)
  (h : ∀ {i j : J} (_ : i ⟶ j) (X : A), IsIso ((R i).map ((adj j).counit.app X)))

include h in
omit [HasDerivedCategory A] [∀ j, HasDerivedCategory.{w} (E j)] in
/-- The counits on complexes are invertible if those on objects are. -/
theorem isIso_map_mapComplexes_counit {i j : J} (f : i ⟶ j) (K : CochainComplex A ℤ) :
    IsIso (((R i).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((adj j).mapComplexes.counit.app K)) :=
  have (n : ℤ) : IsIso ((((R i).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((adj j).mapComplexes.counit.app K)).f n) := h f (K.X n)
  HomologicalComplex.Hom.isIso_of_components _

variable [∀ j, PreservesFiniteLimits (L j)] [∀ j, PreservesFiniteColimits (L j)]
  [∀ j, PreservesFiniteLimits (R j)] [∀ j, PreservesFiniteColimits (R j)]
  (hd : ∀ {i j : J} (_ : i ⟶ j) (X : DerivedCategory A),
    IsIso ((R i).mapDerivedCategory.map ((adj j).mapDerived.counit.app X)))

/-- The functor of counits on derived categories is induced by the one on complexes. -/
def counitsIso : counits (fun j => (adj j).mapComplexes) (isIso_map_mapComplexes_counit adj h) ⋙
    (Functor.whiskeringRight _ _ _).obj Q ≅
      counits (fun j => (adj j).mapDerived) hd ⋙ (Functor.whiskeringLeft _ _ _).obj Q :=
  let θ (j : J) := Functor.isoWhiskerRight (R j).mapDerivedCategoryFactors
      (L j).mapDerivedCategory ≪≫
    Functor.isoWhiskerLeft ((R j).mapHomologicalComplex _) (L j).mapDerivedCategoryFactors
  have hθ (j : J) (K : CochainComplex A ℤ) : (θ j).hom.app K ≫
      Q.map ((adj j).mapComplexes.counit.app K) = (adj j).mapDerived.counit.app (Q.obj K) :=
    (Category.assoc _ _ _).trans
      (WebsterWilliamson.Adjunction.mapDerived_counit_app (adj j) K).symm
  (NatIso.ofComponents θ fun {i j} f => NatTrans.ext (funext fun K =>
    (Iso.eq_comp_inv ((θ j).app K)).1 (counits_hom_ext (fun j => (adj j).mapDerived) (hd f _) (by
      let c := counitsMap (fun j => (adj j).mapComplexes) (isIso_map_mapComplexes_counit adj h) f K
      calc counitsMap (fun j => (adj j).mapDerived) hd f _ ≫ (adj j).mapDerived.counit.app _
          = (adj i).mapDerived.counit.app _ := counitsMap_comp _ hd f _
        _ = (θ i).hom.app K ≫ Q.map (c ≫ (adj j).mapComplexes.counit.app K) := by
          rw [counitsMap_comp, hθ]
        _ = (θ i).hom.app K ≫ Q.map c ≫ (θ j).inv.app K ≫ (θ j).hom.app K ≫
              Q.map ((adj j).mapComplexes.counit.app K) := by
          rw [Iso.inv_hom_id_app_assoc, Functor.map_comp]
        _ = _ := by
          rw [hθ, ← Category.assoc, ← Category.assoc]
          rfl)))).symm

end ComplementaryLemmas.DerivedFunctors

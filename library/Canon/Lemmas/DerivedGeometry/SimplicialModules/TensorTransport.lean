import Canon.Lemmas.DerivedGeometry.SimplicialModules.FamilyTransport
import Canon.Lemmas.DerivedGeometry.SimplicialModules.TupleSlots
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.TensorColimitsComm
import Canon.Lemmas.InfinityCat.TensorUnitTransport
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison

/-!
# The tensor functors of the modules over a simplicial algebra

The modules over a simplicial algebra in the family are the localisation of the tuples with one
position, and chosen lifts over the maps of positions compute their transports.  So a functor of
tensoring with fixed modules is, on tuples, the transport of the pair of the variable and one
fixed tuple over the fold map.

## Main results

* `DerivedGeometry.exists_localisation_isTensorFunctor`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization CobordismGeneral.Localisation
open scoped ZeroObject

namespace DerivedGeometry

open SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- The symmetric monoidal infinity-category of modules over a simplicial algebra. -/
noncomputable abbrev algebraModulesProj (A : SimplicialObject (CommAlgCat.{u} k)) :
    (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1})
      (nerveEquiv.symm A) : SSet.{u + 1}) ⟶ NFin.{u + 1} :=
  familyFibreProj (simplicialModuleFamilyProj k) (nerveEquiv.symm A)

/-- The modules over a simplicial algebra are symmetric monoidal. -/
theorem isSymmetricMonoidal_algebraModulesProj (A : SimplicialObject (CommAlgCat.{u} k)) :
    IsSymmetricMonoidal (algebraModulesProj A) :=
  (isCoCartesianFamily_of_isStableVertical k (isStableVertical_verticalQuasiIso k)).2 _

/-- An isomorphism cancels against its inverse in a composite. -/
theorem comp_conj_cancel {T : Type*} [Category T] {a b c d e g : T} (f : a ⟶ b) (h : b ⟶ c)
    (i : d ≅ c) (H : c ⟶ e) (j : e ⟶ g) :
    (f ≫ h ≫ i.inv) ≫ i.hom ≫ H ≫ j = ((f ≫ h) ≫ H) ≫ j := by
  simp

/-- The edge of a map of positions over `A`. -/
theorem edge_map_positions (A : SimplicialObject (CommAlgCat.{u} k)) {a b : ℕ}
    (f : FinPtd.of.{u + 1} a ⟶ FinPtd.of b) :
    ((nerve.edgeMk f).map (lift (SSet.const (nerveEquiv.symm A)) (𝟙 NFin.{u + 1}))).edge =
      (nerveBase k).app (op ⦋1⦌) (ComposableArrows.mk₁ (positionBase A f)) :=
  Prod.ext
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **The tuples over a simplicial algebra localise to its modules, with all positions**, and
natural lifts compute the transports. -/
theorem exists_localisations_algebraModules (A : SimplicialObject (CommAlgCat.{u} k)) :
    ∃ l : ∀ n, nerve ((base k).Fiber ((A, FinPtd.of n) :
        SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1})) ⟶
        (InfinityCat.fibre (algebraModulesProj A) (NFin.pt n) : SSet.{u + 1}),
      IsLocalizationAt
          (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) (l 1) ∧
        ∀ {a b : ℕ} (f : FinPtd.of.{u + 1} a ⟶ FinPtd.of b)
          {H : (InfinityCat.fibre (algebraModulesProj A) (NFin.pt a) : SSet.{u + 1}) ⟶
            InfinityCat.fibre (algebraModulesProj A) (NFin.pt b)}
          (_ : IsAssociatedFunctor (algebraModulesProj A) (nerve.edgeMk f) H)
          (s : (base k).Fiber (singleBase A) ⥤ (base k).Fiber (A, FinPtd.of.{u + 1} a))
          (t : (base k).Fiber (singleBase A) ⥤ (base k).Fiber (A, FinPtd.of.{u + 1} b))
          (η : s ⋙ Functor.Fiber.fiberInclusion ⟶ t ⋙ Functor.Fiber.fiberInclusion),
          (∀ X, (base k).IsStronglyCocartesian (positionBase A f) (η.app X)) →
            AreNaturallyEquivalent ((nerveMap s ≫ l a) ≫ H) (nerveMap t ≫ l b) := by
  have hp := isSymmetricMonoidal_algebraModulesProj A
  have := hp.isCoCartesianFibration.1
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  obtain ⟨hr, L₀, hL₀, hcc, hfib⟩ := exists_toBase_fibre_localizations
    (fun X {i} f => X.exists_isStronglyCocartesian f) (isStableVertical_verticalQuasiIso k)
    (nerveBase k) (proj k) (nerveMap_base_comp k) (quasiIsoEdges k)
    (nerveEdges_verticalQuasiIso_iff k)
  have sq := isPullback_fibre_slice (simplicialModuleFamilyProj k) (nerveEquiv.symm A)
  choose l₀ hl₀ hloc₀ using fun n => hfib ((A, FinPtd.of n) :
    SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1})
  have : ∀ n, Quasicategory
      (InfinityCat.fibre (algebraModulesProj A) (NFin.pt n) : SSet.{u + 1}) := fun n =>
    quasicategory_fibre _ _
  have : ∀ n, Quasicategory (InfinityCat.fibre (simplicialModuleFamilyProj k)
      ((lift (SSet.const (nerveEquiv.symm A)) (𝟙 NFin.{u + 1})).app _ (NFin.pt n)) :
        SSet.{u + 1}) := fun n => @quasicategory_fibre _ _ _ hr.1 _
  have h₁ := isEquivalence_of_isIso (fibreIsoOfIsPullback sq (NFin.pt 1)).inv
  refine ⟨fun n => l₀ n ≫ (fibreIsoOfIsPullback sq (NFin.pt n)).inv,
    isLocalizationAt_comp_of_isEquivalence (hloc₀ 1) h₁, ?_⟩
  intro a b f H hH s t η hη
  obtain ⟨H₀, hH₀⟩ := IsCoCartesianFibration.exists_isAssociatedFunctor hr
    ((nerve.edgeMk f).map (lift (SSet.const (nerveEquiv.symm A)) (𝟙 NFin.{u + 1})))
  have hq : L₀ ≫ simplicialModuleFamilyProj k = nerveMap (base k) ≫ nerveBase k :=
    hL₀.trans (nerveMap_base_comp k).symm
  have e := (IsAssociatedFunctor.areNaturallyEquivalent_nerveMap_comp.{u, u + 1}
    (a := s) (b := t) (η := η) hr (nerveBase k) hq (fun θ hθ => hcc θ hθ) hη
    (edge_map_positions A f) (hl₀ a) (hl₀ b) hH₀).comp_right
      (fibreIsoOfIsPullback sq (NFin.pt b)).inv
  have hH' : IsAssociatedFunctor (algebraModulesProj A) (nerve.edgeMk f)
      ((fibreIsoOfIsPullback sq (NFin.pt a)).hom ≫ H₀ ≫
        (fibreIsoOfIsPullback sq (NFin.pt b)).inv) := hH₀.of_isPullback sq (nerve.edgeMk f)
  have e' : AreNaturallyEquivalent H ((fibreIsoOfIsPullback sq (NFin.pt a)).hom ≫ H₀ ≫
        (fibreIsoOfIsPullback sq (NFin.pt b)).inv) :=
    hH.areNaturallyEquivalent hp.isCoCartesianFibration rfl hH'
  refine (e'.comp_left _).trans ?_
  exact Eq.mp (congrArg₂ AreNaturallyEquivalent
    (comp_conj_cancel (nerveMap s) (l₀ a) (fibreIsoOfIsPullback sq (NFin.pt a)) H₀ _).symm
    (Category.assoc _ _ _)) e

/-- **A tensor functor of modules over a simplicial algebra is transport of pairs.** -/
theorem exists_localisation_isTensorFunctor {A : SimplicialObject (CommAlgCat.{u} k)}
    {F : (base k).Fiber (A, FinPtd.of.{u + 1} 2) ⥤ (base k).Fiber (singleBase A)}
    (ι : 𝟭 _ ⋙ Functor.Fiber.fiberInclusion ⟶ F ⋙ Functor.Fiber.fiberInclusion)
    (hι : ∀ X, (base k).IsStronglyCocartesian (positionBase A (FinPtd.fold 2)) (ι.app X))
    {n : ℕ} {i : Fin n}
    {V : {j : Fin n // j ≠ i} → (underlying (algebraModulesProj A) : SSet.{u + 1}) _⦋0⦌}
    {G : (underlying (algebraModulesProj A) : SSet.{u + 1}) ⟶ underlying (algebraModulesProj A)}
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor (algebraModulesProj A)
      (NFin.rho.{u + 1} n) (NFin.fold.{u + 1} n) i V G) :
    ∃ (l : nerve ((base k).Fiber (singleBase A)) ⟶
        (underlying (algebraModulesProj A) : SSet.{u + 1}))
      (N : (base k).Fiber (singleBase A)),
      IsLocalizationAt
          (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) l ∧
        AreNaturallyEquivalent (l ≫ G)
          (nerveMap (slotFunctor A (0 : Fin 2) (fun _ => N) ⋙ F) ≫ l) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have hp := isSymmetricMonoidal_algebraModulesProj A
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (InfinityCat.fibre (algebraModulesProj A) (NFin.pt 1) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  obtain ⟨l, hl, key⟩ := exists_localisations_algebraModules A
  -- the fixed modules come from tuples
  obtain ⟨Fc, T, L, hFc, hT, rfl, hLi, hLj⟩ := hG
  have hess : ∀ j, ∃ W : (base k).Fiber (singleBase A), ∀ hj : j ≠ i,
      AreNaturallyEquivalent
        (SSet.const (X := nerve ((base k).Fiber (singleBase A)))
          ((l 1).app _ (nerveEquiv.symm W))) (SSet.const (V ⟨j, hj⟩)) := fun j => by
    by_cases hj : j = i
    · exact ⟨(fibreResolution A).obj 0, fun h => absurd hj h⟩
    · obtain ⟨a, ⟨ha⟩⟩ := exists_vertexIso_of_isLocalizationAt hl (V ⟨j, hj⟩)
      obtain ⟨W, rfl⟩ := nerveEquiv.symm.surjective a
      obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso ha
      exact ⟨W, fun _ => areNaturallyEquivalent_const_of_edge e he⟩
  choose W hW using hess
  obtain ⟨N, θ, hθ⟩ := exists_slot_fold A i W ι hι
  refine ⟨l 1, N, hl, ?_⟩
  have hcoord : AreNaturallyEquivalent (l 1 ≫ L) (nerveMap (slotFunctor A i W) ≫ l (m + 1)) := by
    refine hp.areNaturallyEquivalent_of_rho hFc fun j => ?_
    by_cases hj : j = i
    · subst hj
      have h := key _ (hFc j) (slotFunctor A j W) (𝟭 _)
        (Functor.whiskerLeft (slotFunctor A j W) (membersTrans A (m + 1) j) ≫
          Functor.whiskerRight (slotSelfIso A j W).hom Functor.Fiber.fiberInclusion)
        fun X => isStronglyCocartesian_projMember_comp A j W j (slotSelfIso A j W) X
      rw [Category.assoc]
      refine (hLi.comp_left (l 1)).trans ?_
      rw [Category.comp_id]
      exact (show AreNaturallyEquivalent _ (l 1) from h).symm
    · have h := key _ (hFc j) (slotFunctor A i W) ((Functor.const _).obj (W j))
        (Functor.whiskerLeft (slotFunctor A i W) (membersTrans A (m + 1) j) ≫
          Functor.whiskerRight (slotOtherIso A i W hj).hom Functor.Fiber.fiberInclusion)
        fun X => isStronglyCocartesian_projMember_comp A i W j (slotOtherIso A i W hj) X
      rw [Category.assoc]
      refine ((hLj ⟨j, hj⟩).comp_left (l 1)).trans ?_
      rw [comp_const]
      refine ((hW j hj).symm.trans ?_).trans h.symm
      have hc : nerveMap ((Functor.const ((base k).Fiber (singleBase A))).obj (W j)) =
          SSet.const (X := nerve ((base k).Fiber (singleBase A))) (nerveEquiv.symm (W j)) := rfl
      rw [show nerveMap ((Functor.const ((base k).Fiber (singleBase A))).obj (W j)) ≫ l 1 =
        SSet.const ((l 1).app _ (nerveEquiv.symm (W j))) from
          (congrArg (· ≫ l 1) hc).trans (const_comp _ _)]
      exact areNaturallyEquivalent_refl _
  have hfold := key _ hT (slotFunctor A i W) (slotFunctor A (0 : Fin 2) (fun _ => N) ⋙ F) θ hθ
  rw [← Category.assoc]
  exact (hcoord.comp_right T).trans hfold

end DerivedGeometry

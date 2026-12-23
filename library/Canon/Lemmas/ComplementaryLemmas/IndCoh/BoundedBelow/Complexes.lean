import Canon.Lemmas.ComplementaryLemmas.IndCoh.BoundedBelow.Part
import Canon.Lemmas.ComplementaryLemmas.StableBridge.CompactBounded
import Canon.Lemmas.ComplementaryLemmas.StableBridge.Vect
import Canon.Lemmas.DerivedGeometry.DGModule.UnitHomology
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.Operators.TensorDualisable

/-!
# Complexes with their t-structure

The complexes over a ring that contains the rational numbers act on themselves.  Their standard
t-structure is compatible with filtered colimits, and the ring, a compact complex in degree zero,
generates.  So they are a cocomplete linear infinity-category with a t-structure.

In every such category the action of the compact complexes keeps the objects bounded below, which
are therefore a linear infinity-category over the compact complexes.  The action of all complexes
does not keep them.

The pentagon and triangle rules for the chosen associativity and unit homotopies are a hypothesis
here and are not proved.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 4,
Section 2.2.4.

## Main definitions and results

* `ComplementaryLemmas.isCompatibleWithFilteredColimits_complexTStructure`.
* `ComplementaryLemmas.complexDGCatTCont`: complexes over themselves.
* `ComplementaryLemmas.complexCoefficients`: the tensor product of compact complexes.
* `ComplementaryLemmas.complexPlus`: the objects bounded below.
* `ComplementaryLemmas.exists_not_plus_act`: complexes that are not compact do not act on them.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The standard t-structure on complexes is compatible with filtered colimits**: a homology class
of a filtered colimit comes from a member of the diagram. -/
theorem isCompatibleWithFilteredColimits_complexTStructure
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (complexTStructure R).IsCompatibleWithFilteredColimits.{u} := by
  intro K _ p c hK hc hp
  have hC := FurtherNotions.PerfectModules.isStableCategory_moduleCategory R
  have := hC.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hC
  have key (i : ℤ) (x : (moduleCategory R) _⦋0⦌) :
      (∀ f : (hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift i)) :
        hoFunctor.obj (moduleCategory R)) ⟶ hoObj x, f = 0) ↔
          (moduleOf R x).toDGModule.HomologyVanishes i := by
    obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
    rw [moduleOf_moduleObject, ← forall_hom_shift_unit_eq_zero_iff]
  obtain ⟨k₀⟩ := hK.nonempty_vertex le_rfl
  refine (complexTStructure_ge_iff 0 _).2 fun i hi ↦ (key i _).1 fun f ↦ ?_
  have hx := (FurtherNotions.Generation.isCardinalCompact_iff_of_isShift hC _
    (FurtherNotions.PerfectModules.isShift_shift (SemifreeModule.unit R.1.obj) i)).1
      (isCompactObject_unitObject R)
  obtain ⟨j, α, rfl⟩ := hx.exists_coconeLeg_factor hK hc k₀ f
  exact (congrArg (· ≫ edgeClass (coconeLeg c j))
    ((key i _).2 ((complexTStructure_ge_iff 0 _).1 (hp j) i hi) α)).trans
      (zero_comp (C := hoFunctor.obj (moduleCategory R)))

/-- **The complexes, with their t-structure, as a linear category over themselves.** -/
def complexDGCatTCont (k : Type u) [CommRing k] [Algebra ℚ k] [Nontrivial k]
    [AdditionalLemmas.IsCoherent
      (CoherentMonoidal.associator (isTensorProduct_moduleTensor (groundSemifree k)))
      (CoherentMonoidal.rightUnitor (isTensorProduct_moduleTensor (groundSemifree k))
        (isUnitObject_unitObject (groundSemifree k)
          (isSymmetricMonoidal_modProj (groundSemifree k))))
      (CoherentMonoidal.associator (isTensorProduct_moduleTensor (groundSemifree k)))
      (CoherentMonoidal.leftUnitor (isTensorProduct_moduleTensor (groundSemifree k))
        (isUnitObject_unitObject (groundSemifree k)
          (isSymmetricMonoidal_modProj (groundSemifree k))))] :
    SSet.DGCatTCont.{u} (moduleCategory (groundSemifree k))
      (moduleMonoidalData (groundSemifree k)) where
  toDGCatCont := moduleDGCatCont (groundSemifree k)
  t := complexTStructure (groundSemifree k)
  compatible := isCompatibleWithFilteredColimits_complexTStructure _
  generated := by
    obtain ⟨_, hco, hloc, -⟩ := isPresentable_moduleCategory (groundSemifree k)
    refine ⟨{unitObject (groundSemifree k)},
      small_subsingleton ({unitObject _} : Set ((moduleCategory (groundSemifree k)) _⦋0⦌)), ?_, ?_⟩
    · rintro _ rfl
      exact ⟨isCompactObject_unitObject _, 0, unitObject_mem_heart.2.1⟩
    · have hC := FurtherNotions.PerfectModules.isStableCategory_moduleCategory (groundSemifree k)
      exact (generates_iff hC _).1 ((FurtherNotions.Generation.isCompactGenerator_iff hC hco hloc _).1
        (StableSheaves.isCompactGenerator_unit (groundSemifree k))).2

variable (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/- The associativity and unit homotopies obey the pentagon and triangle rules. -/
variable [hcoh : AdditionalLemmas.IsCoherent
  (CoherentMonoidal.associator (isTensorProduct_moduleTensor R))
  (CoherentMonoidal.rightUnitor (isTensorProduct_moduleTensor R)
    (isUnitObject_unitObject R (isSymmetricMonoidal_modProj R)))
  (CoherentMonoidal.associator (isTensorProduct_moduleTensor R))
  (CoherentMonoidal.leftUnitor (isTensorProduct_moduleTensor R)
    (isUnitObject_unitObject R (isSymmetricMonoidal_modProj R)))]

/-- **The tensor product of compact complexes.** -/
def complexCoefficients : CompactCoefficients.{u} (moduleMonoidalData R) :=
  have := quasicategory_moduleCategory R
  have h := (FurtherNotions.PerfectModules.compactlyGenerated_modTensorCategory R).2
  compactCoefficients (moduleMonoidalData R) (isCompactObject_unitObject R) fun x hx y hy ↦
    (h _).2 (Operators.isDualisable_app_lift_tensor (isTensorProduct_moduleTensor R)
      (fst (moduleCategory R) (moduleCategory R)) (snd (moduleCategory R) (moduleCategory R)) (x, y)
      ((h _).1 hx) ((h _).1 hy))

variable {R} (D : SSet.DGCatTCont.{u} (moduleCategory R) (moduleMonoidalData R))

/-- **The action of compact complexes keeps the objects bounded below.** -/
theorem plus_act_of_isCompactObject {v : (moduleCategory R) _⦋0⦌} (hv : SSet.IsCompactObject.{u} v)
    {x : D.carrier _⦋0⦌} (hx : D.t.plus x) : D.t.plus (D.action.act.app _ (v, x)) := by
  obtain ⟨n, hn⟩ := hx
  have e (v : (moduleCategory R) _⦋0⦌) : (lift (𝟙 _) (const x) ≫ D.action.act).app _ v =
      D.action.act.app _ (v, x) :=
    congrArg (D.action.act.app _) (Prod.ext rfl (InfinityCat.const_app_vertex x v))
  have e' : (lift (const (moduleMonoidalData R).unit) (𝟙 _) ≫ D.action.act).app _ x =
      D.action.act.app _ ((moduleMonoidalData R).unit, x) :=
    congrArg (D.action.act.app _)
      (Prod.ext (InfinityCat.const_app_vertex (moduleMonoidalData R).unit x) rfl)
  have := isIso_homMk_of_invStruct (D.action.invertible.2 x).some
  obtain ⟨m, hm⟩ := exists_ge_app_complexes D.t (D.continuous_left x) ⟨-n,
    ((e _).trans e'.symm) ▸ TStructure.ge_of_iso D.t (asIso
      (Truncated.HomotopyCategory.homMk (D.action.unitor.component x).toTruncated)).symm hn⟩ hv
  exact ⟨-m, by rwa [neg_neg, ← e]⟩

/-- **The objects bounded below of a linear category over complexes**, with the action of the
compact complexes. -/
def complexPlus : D.Plus (complexCoefficients R) :=
  plusOfCompactAction (FurtherNotions.PerfectModules.isStableCategory_moduleCategory R) D
    (fun _ hv _ hx ↦ plus_act_of_isCompactObject D hv hx) _ _

/-- **The tensor product with a complex that is not compact need not keep the complexes bounded
below**: tensoring the ring with the sum of its shifts by `0`, `1`, `2` and so on gives that sum. -/
theorem exists_not_plus_act (k : Type u) [CommRing k] [Algebra ℚ k] [Nontrivial k]
    [AdditionalLemmas.IsCoherent
      (CoherentMonoidal.associator (isTensorProduct_moduleTensor (groundSemifree k)))
      (CoherentMonoidal.rightUnitor (isTensorProduct_moduleTensor (groundSemifree k))
        (isUnitObject_unitObject (groundSemifree k)
          (isSymmetricMonoidal_modProj (groundSemifree k))))
      (CoherentMonoidal.associator (isTensorProduct_moduleTensor (groundSemifree k)))
      (CoherentMonoidal.leftUnitor (isTensorProduct_moduleTensor (groundSemifree k))
        (isUnitObject_unitObject (groundSemifree k)
          (isSymmetricMonoidal_modProj (groundSemifree k))))] :
    ∃ v x, (complexDGCatTCont k).t.plus x ∧
      ¬ (complexDGCatTCont k).t.plus ((complexDGCatTCont k).action.act.app _ (v, x)) := by
  obtain ⟨v, -, hv⟩ := exists_le_not_ge (k := k)
  refine ⟨v, unitObject (groundSemifree k), ⟨0, unitObject_mem_heart.2.1⟩, fun ⟨n, hn⟩ ↦ hv (-n) ?_⟩
  let μ := moduleMonoidalData (groundSemifree k)
  have e : (lift (𝟙 _) (const μ.unit) ≫ μ.tensor).app _ v = μ.tensor.app _ (v, μ.unit) :=
    congrArg (μ.tensor.app _) (Prod.ext rfl (InfinityCat.const_app_vertex μ.unit v))
  exact TStructure.ge_of_iso _
    (@asIso _ _ _ _ _ (isIso_homMk_of_invStruct (μ.invertible.2.2 v).some)) (e ▸ hn)

end ComplementaryLemmas

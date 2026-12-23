import Canon.Bridge.Proofs.StableHomotopy.Spectrum
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrp
import Canon.Other.Proofs.Lemmas.StableHomotopy.InducedMap

/-!
# The two parts of the library' stable homotopy categories

The equivalence of the categories of spectra matches the weak equivalences with the stable
equivalences, so it induces an equivalence of the localizations. It carries the map induced on
homotopy groups by a morphism of the homotopy category to the induced map of the other part of the library.

## Main definitions

* `SequentialSpectrum.hoToOther`, `SequentialSpectrum.hoOtherEquivalence`: the equivalence of the
  homotopy categories.
* `SequentialSpectrum.classesEquivOther X Y`: the bijection of the sets of homotopy classes of
  maps, compatible with induced maps by `SequentialSpectrum.inducedMap_classesEquivOther`.
-/

noncomputable section

open CategoryTheory

namespace SequentialSpectrum

open Canon.StableHomotopy (stableEquivalences)
open Canon.StableHomotopy.Spectrum (inducedMap stableHomotopyFunctor stableHomotopyMap)

/-- The functor between the homotopy categories induced by `SequentialSpectrum.toOther`. -/
def hoToOther : HomotopyCategory.{0} ⥤ stableEquivalences.Localization :=
  Localization.Construction.lift (toOther ⋙ stableEquivalences.Q) fun _ _ f hf =>
    stableEquivalences.Q_inverts _ ((stableEquivalences_toOther_iff f).2 hf)

/-- The functor between the homotopy categories induced by `SequentialSpectrum.ofOther`. -/
def hoOfOther : stableEquivalences.Localization ⥤ HomotopyCategory.{0} :=
  Localization.Construction.lift (ofOther ⋙ toHomotopyCategory) fun _ _ f hf =>
    weakEquivalences.Q_inverts _ ((stableEquivalences_toOther_iff (ofOther.map f)).1 hf)

/-- Reading back and forth is the identity of the homotopy category. -/
theorem hoToOther_comp_hoOfOther : hoToOther ⋙ hoOfOther = 𝟭 HomotopyCategory.{0} :=
  Localization.Construction.uniq _ _ rfl

/-- Reading forth and back is the identity of the other part of the library's homotopy category. -/
theorem hoOfOther_comp_hoToOther :
    hoOfOther ⋙ hoToOther = 𝟭 stableEquivalences.Localization :=
  Localization.Construction.uniq _ _ rfl

/-- The equivalence of the homotopy categories of the two parts of the library. -/
def hoOtherEquivalence : HomotopyCategory.{0} ≌ stableEquivalences.Localization :=
  .mk hoToOther hoOfOther (eqToIso hoToOther_comp_hoOfOther.symm)
    (eqToIso hoOfOther_comp_hoToOther)

/-- The comparison functor of the homotopy categories is bijective on morphisms. -/
theorem bijective_hoToOther_map (A B : HomotopyCategory.{0}) :
    Function.Bijective (hoToOther.map : (A ⟶ B) → _) :=
  hoOtherEquivalence.fullyFaithfulFunctor.map_bijective A B

/-- The bijection of the homotopy classes of maps of the two parts of the library. -/
def classesEquivOther (X Y : SequentialSpectrum.{0}) :
    HomotopyClasses X Y ≃ Canon.StableHomotopy.HomotopyClasses (toOther.obj X) (toOther.obj Y) :=
  Equiv.ofBijective (fun u => hoToOther.map u) (bijective_hoToOther_map _ _)

variable {X Y Z : SequentialSpectrum.{0}}

/-- The class of a map goes to the class of the map. -/
theorem classesEquivOther_map (f : X ⟶ Y) :
    classesEquivOther X Y (toHomotopyCategory.map f) = stableEquivalences.Q.map (toOther.map f) :=
  rfl

/-- The bijection of classes respects composition. -/
theorem classesEquivOther_comp (u : HomotopyClasses X Y) (v : HomotopyClasses Y Z) :
    classesEquivOther X Z (u ≫ v) = classesEquivOther X Y u ≫ classesEquivOther Y Z v :=
  hoToOther.map_comp u v

/-- The bijection of classes respects identities. -/
theorem classesEquivOther_id (X : SequentialSpectrum.{0}) :
    classesEquivOther X X (𝟙 _) = 𝟙 _ :=
  hoToOther.map_id _

/-- A composite of morphisms of the homotopy category acts on the other part of the library's homotopy groups
by the composite of the induced maps. -/
theorem inducedMap_classesEquivOther_comp (u : HomotopyClasses X Y) (v : HomotopyClasses Y Z)
    (n : ℤ) (c : (toOther.obj X).StableHomotopyGroup n) :
    inducedMap (classesEquivOther X Z (u ≫ v)) n c =
      inducedMap (classesEquivOther Y Z v) n (inducedMap (classesEquivOther X Y u) n c) :=
  (congrArg (fun w => inducedMap w n c) (classesEquivOther_comp u v)).trans
    (Canon.StableHomotopy.inducedMap_comp _ _ n c)

/-- The comparison of homotopy groups commutes with the map induced by a morphism of the homotopy
category. -/
theorem inducedMap_classesEquivOther (u : HomotopyClasses X Y) (n : ℤ) (x : X.homotopyGroup n) :
    inducedMap (classesEquivOther X Y u) n (X.homotopyGroupToOther n x) =
      Y.homotopyGroupToOther n (((hoHomotopyGroupCommGrp n).map u).hom x) := by
  let P : MorphismProperty HomotopyCategory.{0} := fun A B f =>
    ∀ x : A.as.obj.homotopyGroup n,
      inducedMap (classesEquivOther A.as.obj B.as.obj f) n (A.as.obj.homotopyGroupToOther n x) =
        B.as.obj.homotopyGroupToOther n (((hoHomotopyGroupCommGrp n).map f).hom x)
  have hQ {A B : SequentialSpectrum.{0}} (f : A ⟶ B) : P (toHomotopyCategory.map f) := fun x =>
    (congrArg (fun v => inducedMap v n _) (classesEquivOther_map f)).trans
      (homotopyGroupEquivOther_map n f x).symm
  have : P.IsStableUnderComposition := ⟨fun {A B C} f g hf hg x => by
    refine (inducedMap_classesEquivOther_comp f g n _).trans ?_
    refine (congrArg _ (hf x)).trans ((hg _).trans (congrArg _ ?_))
    exact (ConcreteCategory.congr_hom ((hoHomotopyGroupCommGrp n).map_comp f g) x).symm⟩
  have hP : P = ⊤ := Localization.Construction.morphismProperty_eq_top P (fun _ _ f => hQ f)
    fun A B w hw x => by
      obtain ⟨y, rfl⟩ := (hw n).2 x
      have h : toHomotopyCategory.map w ≫ Localization.Construction.wInv w hw = 𝟙 _ :=
        (Localization.Construction.wIso w hw).hom_inv_id
      refine (congrArg (inducedMap _ n) (hQ w y).symm).trans ?_
      refine (inducedMap_classesEquivOther_comp _ _ n _).symm.trans ?_
      refine (congrArg (fun v => inducedMap v n _)
        ((congrArg (classesEquivOther A A) h).trans (classesEquivOther_id A))).trans ?_
      refine (ConcreteCategory.congr_hom ((stableHomotopyFunctor n).map_id _) _).trans ?_
      refine congrArg (A.homotopyGroupToOther n) ?_
      exact ((homotopyGroupMulEquivOfIso (Localization.Construction.wIso w hw) n).symm_apply_apply
        y).symm
  exact (hP.symm ▸ trivial : P u) x

end SequentialSpectrum

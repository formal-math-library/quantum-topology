import Canon.CategoryTheory.Localization.Enriched.HomotopyCategory
import Canon.CategoryTheory.Preadditive.Graded
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Monoidal.Ring
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.PreadditiveGradedWidening.RingObjectAmbient

/-- The cartesian monoidal structure of the preorder `Prop`: `p ⊗ q` is a chosen product
(`p ∧ q` up to isomorphism), the unit a terminal object.
See more: Lurie, Higher algebra, p. 8, unnumbered (the notion illustrated; the category is not
printed).
Catalogue: qt-def-ring-object. -/
noncomputable instance propCartesian : CartesianMonoidalCategory Prop :=
  .ofHasFiniteProducts

/-- The braiding of `Prop` given by its cartesian monoidal structure.
See more: Lurie, Higher algebra, p. 8, unnumbered (the category is not
printed).
Catalogue: qt-def-ring-object. -/
noncomputable instance propBraided : BraidedCategory Prop :=
  .ofCartesianMonoidalCategory

/-- The declaration holds of the instance: the unit `𝟙_ Prop` is a commutative ring object.
Degenerate: it is the zero ring.
See more: Lurie, Higher algebra, p. 8, unnumbered.
Catalogue: qt-def-ring-object. -/
noncomputable instance unitCommRingObj : CommRingObj (𝟙_ Prop) :=
  { mul_add := CartesianMonoidalCategory.toUnit_unique _ _
    add_mul := CartesianMonoidalCategory.toUnit_unique _ _ }

/-- The source's `H`, the homotopy category of spaces: simplicial sets with the weak homotopy
equivalences inverted. It receives topological spaces by `ComplementaryLemmas.RingObjectAmbient.toHo`,
and weakly equivalent spaces become isomorphic there. The category of all topological spaces and
homotopy classes of maps is a different one: it keeps the rational numbers with their usual
topology apart from the same set with the discrete topology.
See more: Lurie, Higher algebra, p. 8, unnumbered.
Catalogue: qt-def-ring-object. -/
abbrev Ho : Type 1 := SSet.ClassicalHomotopyCategory.{0}

/-- The functor from topological spaces to `Ho`: a space goes to the class of its singular
simplicial set.
See more: Lurie, Higher algebra, p. 8, unnumbered (the source's category `H`).
Catalogue: qt-def-ring-object. -/
noncomputable abbrev _root_.ComplementaryLemmas.RingObjectAmbient.toHo : TopCat.{0} ⥤ Ho :=
  TopCat.toClassicalHomotopyCategory

open ComplementaryLemmas.RingObjectAmbient

/-- The constant map from a point to the discrete space `Bool` with value `b`.
See more: Lurie, Higher algebra, p. 8, unnumbered (auxiliary; a morphism of `TopCat`, whose image is a
morphism of `Ho`).
Catalogue: qt-def-ring-object. -/
def constMap (b : Bool) : TopCat.of PUnit.{1} ⟶ TopCat.of Bool :=
  TopCat.ofHom (ContinuousMap.const _ b)

/-- In `Ho` the two constant maps from a point to `Bool` are distinct morphisms: weak homotopy
equivalences are bijective on path components, and the two maps meet different ones. So `Ho` is not
thin.
See more: Lurie, Higher algebra, p. 8, unnumbered (the source's category `H`).
Catalogue: qt-def-ring-object. -/
theorem ho_constMap_ne : toHo.map (constMap true) ≠ toHo.map (constMap false) := by
  intro h
  have hinv : SSet.weakHomotopyEquivalences.{0}.IsInvertedBy SSet.π₀Functor := fun _ _ f hf =>
    (isIso_iff_bijective _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat f).1 hf).bijective_mapπ₀
  have : SSet.toClassicalHomotopyCategory.{0}.IsLocalization SSet.weakHomotopyEquivalences :=
    inferInstanceAs (SSet.weakHomotopyEquivalences.Q.IsLocalization _)
  let e := Localization.fac SSet.π₀Functor hinv SSet.toClassicalHomotopyCategory.{0}
  have h₁ : SSet.π₀Functor.map (TopCat.toSSet.map (constMap true)) =
      SSet.π₀Functor.map (TopCat.toSSet.map (constMap false)) :=
    (NatIso.naturality_1 e _).symm.trans ((congrArg
      (fun g => e.inv.app _ ≫ (Localization.lift _ hinv _).map g ≫ e.hom.app _) h).trans
        (NatIso.naturality_1 e _))
  have h₂ : ZerothHomotopy.mk true = ZerothHomotopy.mk false :=
    congrArg (TopCat.zerothHomotopyEquiv (X := TopCat.of Bool)).symm
      (ConcreteCategory.congr_hom h₁ (TopCat.zerothHomotopyEquiv (.mk PUnit.unit)))
  obtain ⟨p⟩ : Joined true false := Quotient.exact h₂
  have h₃ := PreconnectedSpace.constant inferInstance p.continuous (x := 0) (y := 1)
  rw [p.source, p.target] at h₃
  exact Bool.noConfusion h₃

/-- The source's standing assumption fails of the instance: the category `Prop` in which the
ring object lives is not equivalent to `H` (`Prop` is thin, `H` is not).
See more: Lurie, Higher algebra, p. 8, unnumbered.
Catalogue: qt-def-ring-object. -/
theorem prop_not_equivalent_ho : IsEmpty (Prop ≌ Ho) :=
  ⟨fun e => ho_constMap_ne (e.inverse.map_injective (Subsingleton.elim _ _))⟩

/-- Both facts together: a commutative ring object in a braided cartesian monoidal
category that is not equivalent to the homotopy category of spaces.
See more: Lurie, Higher algebra, p. 8, unnumbered.
Catalogue: qt-def-ring-object. -/
theorem commRingObj_outside_ho :
    Nonempty (CommRingObj (𝟙_ Prop)) ∧ IsEmpty (Prop ≌ Ho) :=
  ⟨⟨unitCommRingObj⟩, prop_not_equivalent_ho⟩

end CategoryTheory.PreadditiveGradedWidening.RingObjectAmbient

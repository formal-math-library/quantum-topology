import Canon.CategoryTheory.Preadditive.Graded.Widening.RingObjectOutsideHomotopy
import Canon.Lemmas.HigherCat.LevelComponents
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests of the homotopy category of spaces

Homotopic maps become equal.  A bijection between totally disconnected spaces becomes an
isomorphism, as their simplices are points.  So the rational numbers are identified with the same
set made discrete, though the two spaces are not homotopy equivalent.
-/

section

open CategoryTheory CategoryTheory.PreadditiveGradedWidening.RingObjectAmbient
  CartesianMonoidalCategory

namespace ComplementaryLemmas.RingObjectAmbient

/-- Homotopic maps become equal. -/
theorem toHo_map_eq {X Y : TopCat.{0}} {f g : X ⟶ Y} (h : TopCat.Homotopy f g) :
    toHo.map f = toHo.map g := by
  have : IsIso (SSet.toClassicalHomotopyCategory.map
      (fst (TopCat.toSSet.obj X) (SSet.stdSimplex.obj ⟨1⟩))) :=
    Localization.inverts SSet.weakHomotopyEquivalences.Q SSet.weakHomotopyEquivalences _
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
        (HigherCat.isWeakEquivalence_fst_stdSimplex_one _))
  have hi : SSet.toClassicalHomotopyCategory.map (SSet.ι₀ (X := TopCat.toSSet.obj X)) =
      SSet.toClassicalHomotopyCategory.map SSet.ι₁ := by
    rw [← cancel_mono (SSet.toClassicalHomotopyCategory.map (fst _ _)), ← Functor.map_comp,
      ← Functor.map_comp, SSet.ι₀_fst, SSet.ι₁_fst]
  obtain ⟨k, h₀, h₁⟩ : ∃ k, SSet.ι₀ ≫ k = TopCat.toSSet.map f ∧
      SSet.ι₁ ≫ k = TopCat.toSSet.map g := ⟨h.toSSet.h, h.toSSet.h₀, h.toSSet.h₁⟩
  change SSet.toClassicalHomotopyCategory.map (TopCat.toSSet.map f) =
    SSet.toClassicalHomotopyCategory.map (TopCat.toSSet.map g)
  rw [← h₀, ← h₁, Functor.map_comp, Functor.map_comp, hi]

/-- A bijective continuous map between totally disconnected spaces becomes an isomorphism. -/
theorem isIso_toHo_map {X Y : TopCat.{0}} [TotallyDisconnectedSpace X]
    [TotallyDisconnectedSpace Y] (f : X ⟶ Y) (hf : Function.Bijective f) :
    IsIso (toHo.map f) := by
  have h : (TopCat.toSSetIsoConst X).inv ≫ TopCat.toSSet.map f =
      (Functor.const _).map (↾f) ≫ (TopCat.toSSetIsoConst Y).inv := rfl
  have : IsIso (↾f : (X : Type) ⟶ Y) := (isIso_iff_bijective _).2 hf
  have : IsIso (TopCat.toSSet.map f) := by
    rw [(Iso.inv_comp_eq _).1 h]
    infer_instance
  exact inferInstanceAs (IsIso (SSet.toClassicalHomotopyCategory.map (TopCat.toSSet.map f)))

/-- The rational numbers with the discrete topology and with the usual one are the same object. -/
theorem isIso_toHo_map_rat (f : @TopCat.of ℚ ⊥ ⟶ TopCat.of ℚ) (hf : ∀ q : ℚ, f q = q) :
    IsIso (toHo.map f) := by
  have : @TotallyDisconnectedSpace ℚ ⊥ :=
    letI : TopologicalSpace ℚ := ⊥
    haveI : DiscreteTopology ℚ := ⟨rfl⟩
    inferInstance
  have hr : TotallyDisconnectedSpace (TopCat.of ℚ) :=
    inferInstanceAs (TotallyDisconnectedSpace ℚ)
  exact @isIso_toHo_map (@TopCat.of ℚ ⊥) _ this hr f
    ⟨fun a b h => (hf a).symm.trans (h.trans (hf b)), fun q => ⟨q, hf q⟩⟩

end ComplementaryLemmas.RingObjectAmbient

end

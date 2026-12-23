/-
Tests for the inclusion of open surfaces in open–closed surfaces.
-/
import Canon.ChainFactorization.OpenCategory.Inclusion
import Canon.ChainFactorization.CellularChains.Sanity
import Canon.ChainFactorization.OpenClosedCategory.Sanity
import Canon.Lemmas.ChainFactorization.ConstantTheory.PointCount

/-!
# Tests for `O^d_Λ → OC^d_Λ`

* the inclusion is the identity on objects and on morphisms, with identity comparison maps, and is
  full and faithful;
* no object in its image has a closed boundary, every boundary type without closed boundaries is
  in the image, whatever the number of its intervals, and a circle is not;
* for `d = 0` a disc with one incoming interval goes to the chain that counts one point, with
  sign `+`; the square goes to a chain with nonzero differential;
* the comparison maps are isomorphisms, and two intervals go to two intervals.
-/

noncomputable section

namespace ChainFactorization.OpenInclusionTests

open CategoryTheory DGSymmetricMonoidalCategory CellularChainsTests

/-- The inclusion takes the morphisms of `O^d_Λ` onto all chains between open types. -/
theorem bijective_openInclusion_map (K : Type) [Field K] [CharZero K] (d : ℤ)
    (X Y : Open K d Bool) :
    (openInclusion K d Bool).obj X = X.obj ∧
      Function.Bijective (fun f : X ⟶ Y => (openInclusion K d Bool).map f) :=
  ⟨rfl, ⟨fun _ _ h => InducedCategory.hom_ext h,
    fun g => ⟨(OpenClosed.hasNoClosed K d Bool).homMk g, rfl⟩⟩⟩

/-- The inclusion changes no morphism and its comparison maps are identities. -/
theorem openInclusion_map (K : Type) [Field K] [CharZero K] (d : ℤ) (X Y : Open K d Bool)
    (f : X ⟶ Y) :
    (openInclusion K d Bool).map f = f.hom ∧ (openInclusion K d Bool).μ X Y = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- The image has no closed boundary. -/
theorem numClosed_openInclusion (K : Type) [Field K] [CharZero K] (d : ℤ) (X : Open K d Bool) :
    ((openInclusion K d Bool).obj X).boundary.numClosed = 0 :=
  X.property

/-- Every boundary type made of intervals alone is reached, however many intervals it has, and
one with closed boundaries is not. -/
theorem exists_openInclusion_obj_iff (K : Type) [Field K] [CharZero K] (d : ℤ)
    (α : OpenClosedBoundary Bool) :
    (∃ X : Open K d Bool, ((openInclusion K d Bool).obj X).boundary = α) ↔ α.numClosed = 0 :=
  ⟨fun ⟨X, h⟩ => h ▸ X.property, fun h => ⟨⟨⟨α⟩, h⟩, rfl⟩⟩

/-- Examples: an interval, two intervals and three intervals are in the image; a circle is not. -/
theorem openInclusion_range_values (K : Type) [Field K] [CharZero K] (d : ℤ) :
    (∀ α ∈ [loop, pair, three],
        ∃ X : Open K d Bool, ((openInclusion K d Bool).obj X).boundary = α) ∧
      ¬ ∃ X : Open K d Bool, ((openInclusion K d Bool).obj X).boundary = circle :=
  ⟨fun α hα => (exists_openInclusion_obj_iff K d α).2 (by
      simp at hα; rcases hα with rfl | rfl | rfl <;> rfl),
    fun h => Nat.one_ne_zero ((exists_openInclusion_obj_iff K d circle).1 h)⟩

/-- For `d = 0` a disc with one incoming interval goes to a chain that counts one point, not
minus one. -/
theorem pointCount_openInclusion_counit :
    ∀ (f : (⟨⟨loop⟩, rfl⟩ : Open ℚ 0 Bool) ⟶ ⟨⟨nothing⟩, rfl⟩),
      f.hom = chainClass ℚ 0 ([.disc [(0, some true)], .openIn 0 0] : CellList loop nothing) →
      pointChainCount ℚ loop nothing ((openInclusion ℚ 0 Bool).map f) = 1 := by
  intro f hf
  have hs : CellList.IsNodal
      ([.disc [(0, some true)], .openIn 0 0] : CellList loop nothing) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
      by simp, ?_, by simp, by simp, ?_,
      by simp [CellList.closedInSlots, CellItem.closedInIndex]⟩
    · intro o a h
      obtain ⟨rfl, rfl⟩ : o = 0 ∧ a = 0 := by simpa using h
      exact ⟨rfl, rfl⟩
    · intro a ha h
      simp [CellList.slots, CellItem.word] at ha
      subst ha
      exact absurd h (by decide)
  show pointChainCount ℚ loop nothing f.hom = 1
  rw [hf, pointChainCount_chainClass hs, pointWeight, if_pos]
  rfl

/-- The inclusion does not kill the differential: the square of four intervals goes to a chain
with a nonzero boundary. -/
theorem exists_d_openInclusion_ne_zero :
    ∃ (X Y : Open ℚ 0 (Fin 4)) (f : X ⟶ Y),
      ChainDGCategory.d (R := ℚ) _ _ ((openInclusion ℚ 0 (Fin 4)).map f) ≠ 0 :=
  ⟨⟨⟨fourBranes⟩, rfl⟩, ⟨⟨noBranes⟩, rfl⟩, ObjectProperty.homMk (chainClass ℚ 0 squareDisc),
    OpenClosedTests.d_square_ne_zero.1⟩

/-- The comparison maps are isomorphisms, between the union of the images and the image of the
union, whose intervals are those of both. -/
theorem isIso_openInclusion_μ (K : Type) [Field K] [CharZero K] (d : ℤ) (X Y : Open K d Bool) :
    IsIso ((openInclusion K d Bool).μ X Y) ∧
      ((openInclusion K d Bool).obj (tensorObj (R := K) X Y)).boundary.numOpen =
        X.obj.boundary.numOpen + Y.obj.boundary.numOpen :=
  ⟨(inferInstance : IsIso (𝟙 (tensorObj (R := K) X.obj Y.obj))), rfl⟩

end ChainFactorization.OpenInclusionTests

end

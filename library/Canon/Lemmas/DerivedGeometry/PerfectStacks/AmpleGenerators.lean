import Canon.Lemmas.DerivedGeometry.PerfectStacks.AmpleGeneration
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Generators from an ample line bundle

If a dualisable object pulls back to one with ample coordinates, the pullbacks of the duals of its
powers detect zero objects, as Corollary 3.22 of Ben-Zvi–Francis–Nadler asks of the atlas of a
quotient stack.

## Main results

* `DerivedGeometry.PerfectStacks.AmpleCoordinates.exists_detecting_duals`: the generators.
-/

open CategoryTheory Limits Pretriangulated MonoidalCategory
open CategoryTheory.Triangulated.CompactThick
open scoped MonObj

universe t v u v₀ u₀ r w

namespace DerivedGeometry.PerfectStacks

variable {C₀ : Type u₀} [Category.{v₀} C₀] [MonoidalCategory C₀]
  {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoidal functor takes the powers of an object to the powers of its image. -/
lemma nonempty_iso_map_linePower (q : C₀ ⥤ C) [q.Monoidal] (L₀ : C₀) (n : ℕ) :
    Nonempty (q.obj (linePower L₀ n) ≅ linePower (q.obj L₀) n) := by
  induction n with
  | zero => exact ⟨(Functor.Monoidal.εIso q).symm⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(Functor.Monoidal.μIso q L₀ (linePower L₀ n)).symm ≪≫ whiskerLeftIso _ e⟩

/-- The powers of an object with a dual have duals. -/
lemma exists_exactPairing_linePower (L₀ L₀' : C₀) [ExactPairing L₀ L₀'] (n : ℕ) :
    ∃ D : C₀, Nonempty (ExactPairing (linePower L₀ n) D) := by
  induction n with
  | zero => exact ⟨𝟙_ C₀, ⟨inferInstanceAs (ExactPairing (𝟙_ C₀) (𝟙_ C₀))⟩⟩
  | succ n ih =>
    obtain ⟨D, ⟨_⟩⟩ := ih
    exact ⟨D ⊗ L₀', ⟨inferInstanceAs (ExactPairing (L₀ ⊗ linePower L₀ n) (D ⊗ L₀'))⟩⟩

variable [Preadditive C] [MonoidalPreadditive C] [SymmetricCategory C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ M : C, (tensorLeft M).CommShift ℤ] [∀ M : C, (tensorLeft M).IsTriangulated]
  [∀ M : C, (tensorRight M).CommShift ℤ] [∀ M : C, (tensorRight M).IsTriangulated]
  [HasColimitsOfShape (Discrete (ULift.{t} ℕ)) C]
  [∀ Y : C, PreservesColimitsOfShape (Discrete (ULift.{t} ℕ)) (tensorLeft Y)]
  [∀ Y : C, PreservesColimitsOfShape (Discrete (ULift.{t} ℕ)) (tensorRight Y)]
  {X : ChartSystem.{r, w}} {S : X.Sheaves C} [SymmetricCategory C₀]

/-- **Generators of an atlas with an ample linearised line bundle.** -/
theorem AmpleCoordinates.exists_detecting_duals (q : C₀ ⥤ C) [q.Monoidal] (L₀ L₀' : C₀)
    [ExactPairing L₀ L₀'] (A : AmpleCoordinates S (q.obj L₀))
    (h2 : ∀ a ∈ A.cover, IsUnit (2 : X.ring (X.pt a)))
    (hone : factorsFiniteSums.{t} C (𝟙_ C)) :
    ∃ (G Gd : ULift.{t} ℕ → C₀) (_ : ∀ k, ExactPairing (G k) (Gd k)),
      ∀ N : C, (∀ k (n : ℤ) (f : (q.obj (G k))⟦n⟧ ⟶ N), f = 0) → IsZero N := by
  choose D hD using exists_exactPairing_linePower L₀ L₀'
  refine ⟨fun k => D k.down, fun k => linePower L₀ k.down,
    fun k => @BraidedCategory.exactPairing_swap _ _ _ _ _ _ (hD k.down).some,
    fun N hN => A.isZero_of_sections h2 hone fun n m x => ?_⟩
  obtain ⟨e⟩ := nonempty_iso_map_linePower q L₀ n
  let _ := (hD n).some
  let _ := Functor.Monoidal.mapExactPairing q (linePower L₀ n) (D n)
  let _ : ExactPairing (linePower (q.obj L₀) n) (q.obj (D n)) :=
    exactPairingCongrLeft e.symm (Y := q.obj (D n))
  obtain ⟨f, rfl⟩ :=
    (tensorLeftHomEquiv (𝟙_ C) (linePower (q.obj L₀) n) (q.obj (D n)) (N⟦m⟧)).surjective x
  suffices h : f = 0 by
    rw [h]
    simp [tensorLeftHomEquiv]
  let g : (q.obj (D n))⟦-m⟧ ⟶ N :=
    (shiftFunctor C (-m)).map ((ρ_ _).inv ≫ f) ≫ (shiftShiftNeg N m).hom
  have hg : g = 0 := hN ⟨n⟩ (-m) g
  rw [← cancel_epi (ρ_ (q.obj (D n))).inv, comp_zero]
  refine (shiftFunctor C (-m)).map_injective ?_
  rw [Functor.map_zero, ← cancel_mono (shiftShiftNeg N m).hom, zero_comp]
  exact hg

end DerivedGeometry.PerfectStacks

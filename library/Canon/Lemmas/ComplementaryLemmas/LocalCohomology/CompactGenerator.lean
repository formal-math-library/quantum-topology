import Canon.Lemmas.CategoryTheory.Triangulated.Colocalization
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.DiagramCoreflection.Coreflector
import Canon.Lemmas.InfinityCat.Stable.TStructureCoreflection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.DiagramTStructure

/-!
# Objects killed by functors that preserve colimits

Let functors that preserve small colimits be given on a cocomplete stable infinity-category. If
the objects that they kill have a compact generator, these objects form a coreflective subcategory:
its inclusion has a right adjoint.

## Main results

* `ComplementaryLemmas.LocalCohomology.exists_tStructure_of_compact`: triangulated categories.
* `ComplementaryLemmas.LocalCohomology.exists_isLeftAdjoint_killed`: stable infinity-categories.
-/

universe w v u

open CategoryTheory Limits Pretriangulated Simplicial SSet InfinityCat
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open SatakeTheory (StableHomotopy)
open scoped ZeroObject

noncomputable section

namespace ComplementaryLemmas.LocalCohomology

/-- **A triangulated subcategory with a compact generator is coreflective**: it is the connective
part of a t-structure. -/
theorem exists_tStructure_of_compact {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    [HasCoproducts.{w} C] [LocallySmall.{w} C] (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [∀ J : Type w, P.IsClosedUnderColimitsOfShape (Discrete J)]
    {D : C} (hD : factorsFiniteSums.{w} C D) (hDP : P D)
    (hdet : ∀ Z, P Z → (∀ (n : ℤ) (f : D⟦n⟧ ⟶ Z), f = 0) → IsZero Z) :
    ∃ t : TStructure C, ∀ X, t.le 0 X ↔ P X := by
  let G : PUnit.{w + 1} → C := fun _ => D
  have hP : P = localizing G := le_antisymm
    (le_localizing G (fun _ => hD) P (fun _ => hDP) fun Z hZ h => hdet Z hZ fun n f => h ⟨⟩ n f)
    (localizing_le G P fun _ => hDP)
  exact ⟨{ le _ := P
           ge _ := P.rightOrthogonal
           le_shift _ a _ _ X hX := P.le_shift a X hX
           ge_shift _ a _ _ X hX := P.rightOrthogonal.le_shift a X hX
           zero' _ _ f hX hY := hY f hX
           le_zero_le := le_rfl
           ge_one_le := le_rfl
           exists_triangle_zero_one X := by
            obtain ⟨A, Z, f, g, h, hT, hA, hZ⟩ := exists_colocalization G (fun _ => hD) X
            exact ⟨A, Z, hP ▸ hA, hP ▸ hZ, f, g, h, hT⟩ }, fun _ => Iff.rfl⟩

variable {C : SSet.{u}} (hC : IsStableCategory C) (hc : SSet.IsCocomplete.{w} C) {ι : Type*}
  {E : ι → SSet.{u}} (hE : ∀ i, IsStableCategory (E i)) {F : ∀ i, C ⟶ E i}
  (hF : ∀ i, SSet.PreservesSmallColimits.{w} (F i))

include hC hc hE hF

/-- **The objects killed by functors that preserve small colimits are coreflective** if they have a
compact generator. -/
theorem exists_isLeftAdjoint_killed [UnivLE.{w, u}] [LocallySmall.{w} (StableHomotopy hC)]
    {D : StableHomotopy hC} (hD : factorsFiniteSums.{w} _ D)
    (hDF : ∀ i, IsZero ((StableHomotopy.map hC (hE i) (F i)).obj D))
    (hdet : ∀ Z : StableHomotopy hC, (∀ i, IsZero ((StableHomotopy.map hC (hE i) (F i)).obj Z)) →
      (∀ (n : ℤ) (f : D⟦n⟧ ⟶ Z), f = 0) → IsZero Z) :
    ∃ G : C ⟶ InfinityCat.fullSubcomplex C {x | ∀ i, IsZeroVertex (E i) ((F i).app _ x)},
      InfinityCat.IsLeftAdjoint
        (InfinityCat.fullSubcomplex C {x | ∀ i, IsZeroVertex (E i) ((F i).app _ x)}).ι G := by
  have := hC.quasicategory
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hC) hc
  choose _ _ using fun i => StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hE i) (hF i)
  let K (i : ι) : ObjectProperty (StableHomotopy hC) := (StableHomotopy.map hC (hE i) (F i)).kernel
  have (i : ι) : (K i).IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_kernel _
  have (i : ι) : (K i).IsTriangulated := isTriangulated_kernel _
  have hK (i : ι) (J : Type w) : (K i).IsClosedUnderColimitsOfShape (Discrete J) :=
    have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hC) (hD := hE i) hc (hF i) J
    ⟨fun X ⟨p⟩ => (IsZero.iff_id_eq_zero _).2
      ((isColimitOfPreserves (StableHomotopy.map hC (hE i) (F i)) p.isColimit).hom_ext fun j =>
        (p.prop_diag_obj j).eq_of_src _ _)⟩
  let P : ObjectProperty (StableHomotopy hC) := fun X => ∀ i, K i X
  have : P.IsClosedUnderIsomorphisms := ⟨fun e h i => (K i).prop_of_iso e (h i)⟩
  have : P.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun n => ⟨fun X hX i => (K i).le_shift n X (hX i)⟩ }
  have : P.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ i =>
    (K i).ext_of_isTriangulatedClosed₂ T hT (h₁ i) (h₃ i)
  have : P.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero _, fun i => (K i).prop_of_isZero (isZero_zero _)⟩ }
  have (J : Type w) : P.IsClosedUnderColimitsOfShape (Discrete J) :=
    ⟨fun X ⟨p⟩ i => (hK i J).colimitsOfShape_le _ ⟨⟨p.toColimitPresentation,
      fun j => p.prop_diag_obj j i⟩⟩⟩
  obtain ⟨t, ht⟩ := exists_tStructure_of_compact P hD hDF hdet
  have h := SatakeTheory.CoarseFunctor.isTStructure_of_stableHomotopy hC t
  have hset : {x | t.le 0 (hoObj x : hoFunctor.obj C)} =
      {x | ∀ i, IsZeroVertex (E i) ((F i).app _ x)} := Set.ext fun x =>
    (ht (hoObj x)).trans (forall_congr' fun i =>
      (FurtherTheory.isZeroVertex_iff_isZero (hE i)).symm)
  rw [hset] at h
  obtain ⟨R, ⟨adj⟩, -⟩ := exists_adjunction_of_coreflections (D := ⟨C, hC.quasicategory⟩)
    (P := {x | ∀ i, IsZeroVertex (E i) ((F i).app _ x)}) fun x => by
      obtain ⟨e, he⟩ := h.exists_isStronglyFinal_overObjects x
      exact ⟨_, ⟨x, e, he, rfl⟩, overObjects.arrow_end e⟩
  exact ⟨R.hom, adj.isLeftAdjoint⟩

end ComplementaryLemmas.LocalCohomology

import Canon.LanglandsSatake.Torus.PointDivisor
import Canon.LanglandsStatement.TorusDivisor.Sanity
import Canon.Lemmas.LanglandsSatake.Torus.FusionDetermined
import Canon.Lemmas.LanglandsSatake.Torus.GrassmannianFibre
import Canon.Lemmas.LanglandsSatake.Torus.LoopClassUnique

/-!
# Tests for the divisor of a point of the Beilinson–Drinfeld Grassmannian of a torus

It is the divisor of the corresponding point of the fibre, the unit section has divisor zero and
no other, a point has one divisor and it is supported on the entries, the loop class at a rational
point is minus the coefficient there, and on the affine line a point has any given cocharacter
as its coefficient at an entry.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace LanglandsSatake.Torus.PointDivisorTests

open AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left] [IsLocallyNoetherian X.left]
  {I : Type u} [Finite I]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- It is the divisor of the point of the fibre over the tuple of the point. -/
theorem isPointDivisor_iff_hasDivisor (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I)
    (a : {a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k) // pointTuple a = x})
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) :
    IsPointDivisor a.1 D ↔ TorusFibre.HasDivisor (algebraFibreEquiv x a) D := by
  obtain ⟨a, rfl⟩ := a
  exact (hasDivisor_fibreEquiv algSpecBaseIso a D).symm

omit [Module.Finite ℤ M] in
/-- A point has one divisor, supported on the entries of its tuple. -/
theorem existsUnique_isPointDivisor
    (a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k)) :
    ∃! D, IsPointDivisor a D ∧ D ∈ entryDivisors M (pointTuple a) := by
  obtain ⟨D, hD, h⟩ := existsUnique_isTorusDivisor_point a
  exact ⟨D, ⟨hD, mem_entryDivisors_of_isTorusDivisor_point a D hD⟩, fun D' h' => h D' h'.1⟩

/-- The unit section has divisor zero and no other. -/
theorem isPointDivisor_unit_iff [Flat (torusScheme k M).hom]
    [LocallyOfFinitePresentation (torusScheme k M).hom]
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I)
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) :
    IsPointDivisor
        ((unit X (torusScheme k M) I).app (CommAlgCat.of k k) (ULift.up (algSpecBaseIso.hom ≫ x)))
        D ↔
      D = 0 := by
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.1 inferInstance
  have h0 : IsPointDivisor
      ((unit X (torusScheme k M) I).app (CommAlgCat.of k k) (ULift.up (algSpecBaseIso.hom ≫ x)))
      (0 : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) := by
    show IsTorusDivisor ((TrivialisedTorsor.Class.unit (torusScheme k M) (openInclusion
      (offGraphs (algSpecBaseIso.hom ≫ x)))).pullbackOpen
        (lift (𝟙 X) (toUnit X ≫ algebraPoint k)) le_rfl) 0
    rw [TrivialisedTorsor.Class.pullbackOpen_trivial]
    have hx : algebraPoint k ≫ algSpecBaseIso.hom ≫ x = x := by
      rw [show algebraPoint k = (algSpecBaseIso (k := k)).inv from rfl, Iso.inv_hom_id_assoc]
    have : Nonempty ((lift (𝟙 X) (toUnit X ≫ algebraPoint k)).left ⁻¹ᵁ
        offGraphs (algSpecBaseIso.hom ≫ x) : X.left.Opens) := by
      rw [← offEntries_comp, hx]
      exact nonempty_offEntries
    exact TorusDivisorTests.isTorusDivisor_unit
  refine ⟨fun h => (existsUnique_isTorusDivisor_point _).unique h h0, ?_⟩
  rintro rfl
  exact h0

/-- The loop class of a point at a rational point of the curve is minus the coefficient of its
divisor there, as the trivialisation is a section of the torsor times the inverse loop. -/
theorem hasLoopClassAt_of_isPointDivisor
    {a : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k)}
    {D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)} (h : IsPointDivisor a D)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ r, TrivialisedTorsor.toClass r = curveClass a ∧
      ∀ y, HasLoopClassAt r p y ↔ y = cocharacterPoint k (-D p) := by
  obtain ⟨-, -, r, hr, hD⟩ := h
  have hp : HasLoopClassAt r p (cocharacterPoint k (-D p)) :=
    hasLoopClassAt_of_hasCoefficientAt_of_smooth (hD p)
  exact ⟨r, hr, fun y => ⟨fun hy => hasLoopClassAt_unique hy hp, fun hy => hy ▸ hp⟩⟩

/-- On the affine line, over a tuple of one point, every cocharacter is the coefficient there of
exactly one point, and for a non-zero cocharacter zero is not the divisor of that point. -/
theorem exists_isPointDivisor_single [CharZero k]
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ affineLine k) (l : M →+ ℤ) :
    letI := isSeparated_affineLine k
    haveI : SmoothOfRelativeDimension 1 (affineLine k).hom :=
      AffineLine.smoothOfRelativeDimension_toBase k
    haveI := connectedSpace_affineLine k
    haveI := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace (affineLine k).hom
    haveI := SmoothOfRelativeDimension.smooth (n := 1) (affineLine k).hom
    haveI : IsLocallyNoetherian (affineLine k).left :=
      LocallyOfFiniteType.isLocallyNoetherian (affineLine k).hom
    ∃! a : {a : (grassmannian (affineLine k) (torusScheme k M) PUnit.{u + 1}).obj
        (CommAlgCat.of k k) // pointTuple a = tuple fun _ => p},
      IsPointDivisor a.1 (Finsupp.single p l) ∧ (l ≠ 0 → ¬ IsPointDivisor a.1 0) := by
  let := isSeparated_affineLine k
  have : SmoothOfRelativeDimension 1 (affineLine k).hom :=
    AffineLine.smoothOfRelativeDimension_toBase k
  have := connectedSpace_affineLine k
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace (affineLine k).hom
  have := SmoothOfRelativeDimension.smooth (n := 1) (affineLine k).hom
  have : IsLocallyNoetherian (affineLine k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (affineLine k).hom
  have hmem : Finsupp.single p l ∈ entryDivisors M (tuple fun _ : PUnit.{u + 1} => p) :=
    fun q hq => ⟨PUnit.unit, by
      rw [coord_tuple]
      exact (Finset.mem_singleton.1 (Finsupp.support_single_subset hq)).symm⟩
  obtain ⟨a, ha, h⟩ := existsUnique_point_isTorusDivisor _ _ hmem
  refine ⟨a, ⟨ha, fun hl h0 => hl ?_⟩, fun b hb => h b hb.1⟩
  exact Finsupp.single_eq_zero.1 ((existsUnique_isTorusDivisor_point a.1).unique ha h0)

end LanglandsSatake.Torus.PointDivisorTests

end

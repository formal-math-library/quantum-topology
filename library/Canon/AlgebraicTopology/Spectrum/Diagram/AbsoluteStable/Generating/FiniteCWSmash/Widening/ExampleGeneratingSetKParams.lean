import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.FiniteCWSmash

namespace GeneratingSetKWidening

open CategoryTheory Limits HomotopicalAlgebra OnePoint unitInterval PointedTop
  MatrixGroupSpectrum WSpace Topology Set

noncomputable section

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

/-- The printed case back: MMSS's `K` is the operator at the boundary inclusions and the end
inclusions. -/
theorem absoluteGeneratingSetK_eq (Sk : Set FiniteCW.{0}) (hSk : IsSkeletonW Sk) (T : Tensor)
    (E : ∀ A, SuspensionPrespectrum A) (P : ∀ A, FreeOn (E A).suspension ((sphere ℝ).level 1))
    (Q : ∀ A, FreeOn A ((sphere ℝ).level 0)) (F : FiniteCW.{0} → TopCat.{0} ⥤ WT)
    (adj : ∀ A, F A ⊣ eval A) :
    absoluteGeneratingSetK Sk hSk T E P Q F adj =
      absoluteGeneratingAcyclicQCofibrations Sk T E P Q F adj sphereDiskInclusions
        diskCylinderInclusions :=
  rfl

/-- The boundary `∂D⁰ = S⁻¹` of the `0`-disk is empty. -/
theorem diskBoundary_zero_isEmpty : IsEmpty (TopCat.diskBoundary.{0} 0) := by
  refine ⟨fun x => ?_⟩
  have hx := (x : ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1)).down.2
  rw [mem_sphere_zero_iff_norm,
    Subsingleton.elim ((x : ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1)).down :
      EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at hx
  exact zero_ne_one hx

/-- Every disk `Dⁿ` has a point, its centre. -/
theorem disk_nonempty (n : ℕ) : Nonempty (TopCat.disk.{0} n) :=
  ⟨(ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩ :
    ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))⟩

/-- At the class `J` := the boundary inclusions `∂Dⁿ → Dⁿ` (not MMSS's `J`), the operator contains
the free map `F_A(∂D⁰ → D⁰)`, that is `F_A(∅ → ∗)`, for each `A` of the set. -/
theorem free_diskBoundaryInclusion_mem (Sk : Set FiniteCW.{0}) (T : Tensor)
    (E : ∀ A, SuspensionPrespectrum A) (P : ∀ A, FreeOn (E A).suspension ((sphere ℝ).level 1))
    (Q : ∀ A, FreeOn A ((sphere ℝ).level 0)) (F : FiniteCW.{0} → TopCat.{0} ⥤ WT)
    (adj : ∀ A, F A ⊣ eval A) (Igen : MorphismProperty CompHaus.{0}) (A : FiniteCW.{0})
    (hA : A ∈ Sk) :
    absoluteGeneratingAcyclicQCofibrations Sk T E P Q F adj Igen
      (MorphismProperty.ofHoms TopCat.diskBoundaryInclusion.{0})
      ((F A).map (TopCat.diskBoundaryInclusion.{0} 0)) :=
  Or.inl ⟨A, hA, ⟨MorphismProperty.ofHoms.mk 0⟩⟩

/-- The boundary inclusion `∂D⁰ → D⁰` (that is `∅ → ∗`) is not an end inclusion `Dⁿ → Dⁿ × I`:
its source is empty, and `Dⁿ` is not. -/
theorem diskBoundaryInclusion_zero_not_mem_diskCylinderInclusions :
    ¬ diskCylinderInclusions (TopCat.diskBoundaryInclusion.{0} 0) := by
  rw [diskCylinderInclusions, MorphismProperty.ofHoms_iff]
  rintro ⟨n, h⟩
  have h1 : TopCat.diskBoundary.{0} 0 = TopCat.disk.{0} n := congrArg Arrow.left h
  have e : IsEmpty (TopCat.disk.{0} n) := by
    rw [← h1]
    exact diskBoundary_zero_isEmpty
  exact (not_isEmpty_iff.2 (disk_nonempty n)) e

/-- The class of boundary inclusions of `TopCat` is not MMSS's `J`. -/
theorem boundaryInclusions_ne_diskCylinderInclusions :
    MorphismProperty.ofHoms TopCat.diskBoundaryInclusion.{0} ≠ diskCylinderInclusions := by
  intro h
  apply diskBoundaryInclusion_zero_not_mem_diskCylinderInclusions
  rw [← h]
  exact MorphismProperty.ofHoms.mk 0

/-- At the class `I` := every map of compact Hausdorff spaces (not MMSS's `I`), the operator
contains MMSS's `K`. -/
theorem absoluteGeneratingSetK_le_top (Sk : Set FiniteCW.{0}) (hSk : IsSkeletonW Sk) (T : Tensor)
    (E : ∀ A, SuspensionPrespectrum A) (P : ∀ A, FreeOn (E A).suspension ((sphere ℝ).level 1))
    (Q : ∀ A, FreeOn A ((sphere ℝ).level 0)) (F : FiniteCW.{0} → TopCat.{0} ⥤ WT)
    (adj : ∀ A, F A ⊣ eval A) :
    absoluteGeneratingSetK Sk hSk T E P Q F adj ≤
      absoluteGeneratingAcyclicQCofibrations Sk T E P Q F adj ⊤ diskCylinderInclusions := by
  intro X Y f hf
  rcases hf with hf | ⟨A, hA, M, inl, inr, hpo, K, L, i, -, po, he⟩
  · exact Or.inl hf
  · exact Or.inr ⟨A, hA, M, inl, inr, hpo, K, L, i, trivial, po, he⟩

/-- The empty compact Hausdorff space. -/
def emptyCompHaus : CompHaus.{0} := CompHaus.of PEmpty.{1}

/-- The identity of the empty space is not a boundary inclusion `∂Dⁿ → Dⁿ`: its target is empty,
and `Dⁿ` is not. The separating map is a simple one; the instance `⊤` itself is not degenerate. -/
theorem id_empty_not_mem_sphereDiskInclusions :
    ¬ sphereDiskInclusions (𝟙 emptyCompHaus) := by
  rw [sphereDiskInclusions, MorphismProperty.ofHoms_iff]
  rintro ⟨n, h⟩
  have h1 : emptyCompHaus = diskCompHaus n := congrArg Arrow.right h
  have e : IsEmpty (diskCompHaus n) := by
    rw [← h1]
    exact inferInstanceAs (IsEmpty PEmpty.{1})
  have x : TopCat.disk.{0} n := Classical.choice (disk_nonempty n)
  exact e.false x

/-- The class of all maps of compact Hausdorff spaces is not MMSS's `I`. -/
theorem top_ne_sphereDiskInclusions :
    (⊤ : MorphismProperty CompHaus.{0}) ≠ sphereDiskInclusions := by
  intro h
  apply id_empty_not_mem_sphereDiskInclusions
  rw [← h]
  trivial

/-- At the empty set of objects the operator is empty, whatever the two classes of maps. This
instance is degenerate: it shows the width in the set of objects, nothing more. -/
theorem absoluteGeneratingAcyclicQCofibrations_empty (T : Tensor)
    (E : ∀ A, SuspensionPrespectrum A) (P : ∀ A, FreeOn (E A).suspension ((sphere ℝ).level 1))
    (Q : ∀ A, FreeOn A ((sphere ℝ).level 0)) (F : FiniteCW.{0} → TopCat.{0} ⥤ WT)
    (adj : ∀ A, F A ⊣ eval A) (Igen : MorphismProperty CompHaus.{0})
    (Jgen : MorphismProperty TopCat.{0}) :
    absoluteGeneratingAcyclicQCofibrations ∅ T E P Q F adj Igen Jgen = ⊥ := by
  ext X Y f
  refine ⟨fun hf => ?_, fun hf => hf.elim⟩
  rcases hf with ⟨A, hA, -⟩ | ⟨A, hA, -⟩
  · exact hA.elim
  · exact hA.elim

/-- The one-point space, based at its point, lies in `W`: it is Hausdorff and discrete, and a
discrete space is a CW complex with one `0`-cell a point. -/
theorem isFiniteCW_point : IsFiniteCW (⟨PUnit.{1}, PUnit.unit⟩ : PointedTop.{0}) := by
  refine ⟨inferInstanceAs (T2Space PUnit.{1}), CWComplex.ofDiscreteTopology,
    RelCWComplex.finite_of_finite_cells ?_⟩
  refine Finite.of_injective (fun _ => ()) ?_
  rintro ⟨_ | n, a⟩ ⟨_ | m, b⟩ -
  · exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := (univ : Set PUnit.{1})) a b))
  · exact PEmpty.elim b
  · exact PEmpty.elim a
  · exact PEmpty.elim a

/-- The one-point object of `W`. -/
def pointW : FiniteCW.{0} := ⟨⟨PUnit.{1}, PUnit.unit⟩, isFiniteCW_point⟩

/-- The empty set of objects is not a skeleton of `W`: the one-point object has no representative
in it. -/
theorem not_isSkeletonW_empty : ¬ IsSkeletonW (∅ : Set FiniteCW.{0}) := by
  rintro ⟨h, -⟩
  obtain ⟨B, hB, -⟩ := h pointW
  exact hB

end

end GeneratingSetKWidening

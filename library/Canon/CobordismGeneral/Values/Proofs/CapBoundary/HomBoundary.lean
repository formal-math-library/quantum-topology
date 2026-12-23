import Canon.CobordismGeneral.Values.Proofs.CapBoundary.BoundaryStart
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.StraightenedCollar
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.TriangleFace

/-!
# The boundary of the cap is that of the cut sphere

The boundary of the cap is spread from its top triangle, the triangle moves through its stages to
the first collar, the collar through its stages to the last, and the last straightens into the
product of the cut sphere with the interval, all away from the ends.  So the restrictions of maps
to the sides of the corner are homotopic to those of the cut sphere.

## Main results

* `CobordismGeneral.Values.isHomotopic_precomp_cubeCapBoundary_cutSphere`: on the boundary.
* `CobordismGeneral.Values.isHomotopic_precomp_capSides`: on the sides.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow (MovingGrid Local.Index Local.Diagram)
open CobordismLow.Local (part part_mono)
open CobordismGeneral.Generation (cubePairIndex cubeCornerBoundary cubeCapBoundary pairFraming
  filtration FramingSpace)
open CobordismGeneral.Slices (regularMap)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- Equal bordisms give homotopic restrictions. -/
theorem isHomotopic_precomp_boundarySides_of_eq
    {τ τ' : ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)) _⦋0⦌}
    (hτ : AvoidsEnds (τ.1 : StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1
      (collarLen n) ⦋0⦌))
    (hτ' : AvoidsEnds (τ'.1 : StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1
      (collarLen n) ⦋0⦌)) (e : τ = τ') (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (boundarySides hτ) G)
      (Canon.mapSpace.precomp (boundarySides hτ') G) := by
  subst e
  exact .refl _

/-- The value of the boundary of the cap on the top triangle is a moving triangle at its start. -/
theorem exists_cubeCapBoundary_topTriangleCube :
    ∃ γ : C(I, FramingSpace 1 (n + 1 + 1)), γ 1 = cutFraming n ∧
      ((cubeCapBoundary n).app (collarIndex n)).app (op ⦋0⦌)
          ⟨topTriangleCube n, face_topTriangleCube_mem⟩ =
        levelVertex (L := op ⦋0⦌) (isPlaced_movedTriangle γ) (continuousOn_movedLabel γ)
          (ContinuousMap.const _ ((0 : I), (0 : I))) := by
  set t := (Generation.framingSimplices 1 (n + 2)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    (coordinateFraming (n := n + 2) (k := 1) (by omega))
  set g := (CobordismLow.Sites.singReading (FramingSpace 1 (n + 2))).read t
  let x₀ : Canon.TopologicalSimplex 0 := stdSimplex.vertex (S := ℝ) (0 : Fin 1)
  obtain ⟨γ, hγ₀, hγ⟩ := exists_turningPath (pairFraming n 0 (g x₀))
  refine ⟨γ, hγ, Subtype.ext ?_⟩
  refine Eq.trans ?_ (movedTriangle_zero γ 0).symm
  refine family_eq_triangleMember γ ((Generation.isBirthModel_pairFamilies n 0 (c := collarIndex n)
    (l := op ⦋0⦌) ⟨topTriangleCube n, face_topTriangleCube_mem_region⟩).isProfileModel_standardFrame
      (pairFraming n 0) le_rfl (by omega)) g ?_ (fun s ↦ ?_) fun X s ↦ ?_
  · exact funext fun r ↦ IntervalFamily.ext (funext fun i ↦ funext fun s ↦
      (faceGrid_topTriangleCube r i _).1) (funext fun i ↦ funext fun s ↦
      (faceGrid_topTriangleCube r i _).2)
  · rw [show s = x₀ from Subtype.ext (funext fun i ↦ by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      simpa [x₀] using s.2.2), hγ₀]
  · simp [CobordismLow.Slices.triangleProfile, CobordismLow.Slices.firstShare,
      CobordismLow.Sites.pairProfile]

/-- **The boundary of the cap gives, up to homotopy, the map of the cut sphere.** -/
theorem isHomotopic_precomp_cubeCapBoundary_cutSphere (n : ℕ) (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (cubeCapBoundary n) G)
      (Canon.mapSpace.precomp (cubeSidesAt (isEmptyAtEnds_cutSphere (n := n)) ≫
        regularMap (n + 1)) G) := by
  obtain ⟨γ, hγ, h⟩ := exists_cubeCapBoundary_topTriangleCube (n := n)
  refine (isHomotopic_precomp_cubeCapBoundary _ (avoidsEnds_movedTriangle γ _) h G).trans ?_
  refine (isHomotopic_precomp_levelVertex (isPlaced_movedTriangle γ) (continuousOn_movedLabel γ)
    (fun _ g ↦ avoidsEnds_movedTriangle γ g)
    ⟨fun u ↦ (u, u), continuous_id.prodMk continuous_id⟩ G).trans ?_
  refine (isHomotopic_precomp_boundarySides_of_eq (avoidsEnds_movedTriangle γ _)
    (τ' := levelVertex (L := op ⦋0⦌) (isPlaced_movedCollar n) (tag := zeroTag _)
      (fun _ ↦ continuousOn_const) (ContinuousMap.const _ ((0 : I), (1 : I))))
    (avoidsEnds_movedCollar _) (Subtype.ext (movedTriangle_one γ hγ)) G).trans ?_
  refine (isHomotopic_precomp_levelVertex (isPlaced_movedCollar n) (tag := zeroTag _)
    (fun _ ↦ continuousOn_const) (fun _ g ↦ avoidsEnds_movedCollar g)
    ((ContinuousMap.const I (0 : I)).prodMk (ContinuousMap.id I)) G).symm.trans ?_
  refine (isHomotopic_precomp_boundarySides_of_eq (avoidsEnds_movedCollar _)
    (τ' := collarStage (ContinuousMap.const _ (0 : I))) (avoidsEnds_collarZero _)
    (Subtype.ext movedCollar_zero) G).trans ?_
  exact (isHomotopic_precomp_levelVertex (isPlaced_collar n) (tag := zeroTag _)
    (fun _ ↦ continuousOn_const) (fun _ g ↦ avoidsEnds_collarZero g)
    (ContinuousMap.id I) G).trans (isHomotopic_precomp_collarZero_one G)

/-- **On the sides of the corner the boundary of the cap is, up to homotopy, the product of the
cut sphere with the interval.** -/
theorem isHomotopic_precomp_capSides (n : ℕ) (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (CobordismLow.Local.Sub.homOfLE
        (part_mono (show Generation.cubeWith n CobordismLow.Local.pairCorner
          CobordismLow.Local.cornerSides ≤ cubeCornerBoundary n from
            Generation.cubeWith_mono n CobordismLow.Local.cornerSides_le)) ≫ cubeCapBoundary n) G)
      (Canon.mapSpace.precomp (capSides n ≫ regularMap (n + 1)) G) := by
  have h := (isHomotopic_precomp_cubeCapBoundary_cutSphere n G).postcomp
    (Canon.mapSpace.precomp (CobordismLow.Local.Sub.homOfLE (part_mono
      (show Generation.cubeWith n CobordismLow.Local.pairCorner CobordismLow.Local.cornerSides ≤
        cubeCornerBoundary n from
          Generation.cubeWith_mono n CobordismLow.Local.cornerSides_le))) G)
  rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp] at h
  rw [show capSides n ≫ regularMap (n + 1) =
      CobordismLow.Local.Sub.homOfLE (part_mono (Generation.cubeWith_mono n
        CobordismLow.Local.cornerSides_le)) ≫
        cubeSidesAt (isEmptyAtEnds_cutSphere (n := n)) ≫ regularMap (n + 1) from
      Category.assoc _ _ _]
  exact h

end CobordismGeneral.Values

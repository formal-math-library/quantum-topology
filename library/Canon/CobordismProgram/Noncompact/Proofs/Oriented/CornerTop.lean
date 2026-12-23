import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCornersModel
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundCutTop

/-!
# The top of the corner of a round disc with a cut

The triangle on the top of the corner of a plane, a tilt and a middle interval is, read at the
index of cuts, the cut of the round disc with that data and middle, read backwards.

## Main definitions

* `CobordismProgram.Oriented.CornerData.cornerCut`: the top of the corner at the index of cuts.

## Main results

* `CobordismProgram.Oriented.CornerData.map_topIndexHom_cornerCut`: it is the top.
* `CobordismProgram.Oriented.CornerData.strNcToUpper_app_eq_cornerCut`: paired with a point of
  the bundle it is the cut, read backwards.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism
open HigherCat hiding cellIndex
open HigherBord CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Local (Index part pairIndex pairCorner)
open CobordismLow.Opens (value)
open CobordismLow.Sites (dotForm)
open CobordismGeneral.Values (reflectTimes)

noncomputable section

namespace CobordismProgram.Oriented

/-- The index of a triangle as that of a cut. -/
def topIndexInv : Index.mk 1 (cellIndex 2 0) ⟶ lowIndex.obj cutIndex :=
  (𝟙 _, Quiver.Hom.op fun i ↦ match i with
    | 0 => 𝟙 ⦋2⦌
    | 1 => 𝟙 ⦋0⦌)

/-- It is inverse to that of cuts as triangles. -/
theorem topIndexInv_comp_topIndexHom : topIndexInv ≫ topIndexHom = 𝟙 _ :=
  Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))

namespace CornerData

variable {P : Type} [TopologicalSpace P] (D : CornerData P) (p : P)

/-- The face of the corner at the index of cuts. -/
abbrev cutFace : Index.mk 1 pairIndex ⟶ lowIndex.obj cutIndex := topFace ≫ topIndexInv

/-- It lies in the corner. -/
theorem cutFace_mem : Local.face cutFace ∈ pairCorner :=
  pairCorner.lower (Local.face_comp_le topFace topIndexInv) topFace_mem

/-- **The top of the corner at the index of cuts.** -/
def cornerCut : (minimumSub.toDiagram.obj (lowIndex.obj cutIndex)) _⦋0⦌ :=
  ((D.cornerAt p).app _).app _ ⟨cutFace, cutFace_mem⟩

/-- As a triangle it is the top of the corner. -/
theorem map_topIndexHom_cornerCut :
    (minimumSub.toDiagram.map topIndexHom).app _ (D.cornerCut p) =
      ((D.cornerAt p).app _).app _ ⟨topFace, topFace_mem⟩ :=
  (app_map_apply (D.cornerAt p) topIndexHom (L := op ⦋0⦌) ⟨cutFace, cutFace_mem⟩).symm.trans
    (congrArg (((D.cornerAt p).app _).app (op ⦋0⦌)) (Subtype.ext ((Category.assoc _ _ _).trans
      ((congrArg (topFace ≫ ·) topIndexInv_comp_topIndexHom).trans (Category.comp_id _)))))

/-- The data of the top, as a vertex. -/
abbrev atVertex : CornerData (Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
  D.comap (ContinuousMap.const _ p)

/-- The intervals of the top. -/
theorem intervals_cornerCut (s : Canon.TopologicalSimplex 0) :
    (∀ j : Fin 3, ((D.cornerCut p).1.family.intervals (0 : Fin 2)).lo j s =
        ![-4, D.low p, 2] j ∧
      ((D.cornerCut p).1.family.intervals (0 : Fin 2)).hi j s = ![-2, D.high p, 4] j) ∧
    ∀ j : Fin 1, ((D.cornerCut p).1.family.intervals (1 : Fin 2)).lo j s = 2 ∧
      ((D.cornerCut p).1.family.intervals (1 : Fin 2)).hi j s = 4 :=
  ⟨fun j ↦ by fin_cases j <;> exact ⟨rfl, rfl⟩, fun j ↦ by fin_cases j; exact ⟨rfl, rfl⟩⟩

/-- The times over the top. -/
theorem mem_span_cutFace (s : Canon.TopologicalSimplex 0) {w : Fin 2 → ℝ} (hw : dotForm w w < 4) :
    (![dotForm (D.tilt p) w, dotForm w w] : Fin 2 → ℝ) ∈
        (CobordismLow.Sites.faceGrid (D.atVertex p).grid cutFace).span s ↔
      2 < w 0 ^ 2 + w 1 ^ 2 := by
  obtain ⟨hl, hr⟩ := abs_lt.1 (abs_dotForm_lt_two (D.tilt_le p) hw)
  rw [← dotForm_self]
  refine ⟨fun h ↦ (h 1).1, fun h ↦ Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, h, hw⟩⟩
  · show (-4 : ℝ) < dotForm (D.tilt p) w
    linarith
  · show dotForm (D.tilt p) w < (4 : ℝ)
    linarith

/-- The face at the index of cuts keeps the label. -/
theorem toList_colour_cutFace_length : 0 < (CobordismLow.Sites.colour cutFace).toList.length :=
  Nat.zero_lt_one

/-- **The points of the top**: those of the tilted cap over `2 < w₀ ^ 2 + w₁ ^ 2 < 4`. -/
theorem mem_total_cornerCut (z : Point 2 0) :
    z ∈ (D.cornerCut p).1.family.total ↔
      ∃ w : Fin 2 → ℝ, (2 < w 0 ^ 2 + w 1 ^ 2 ∧ w 0 ^ 2 + w 1 ^ 2 < 4) ∧
        reflectTimes 1 (discPoint (D.plane p) (D.tilt p) w) = z.1 :=
  (((D.atVertex p).isPlaced_patches cutFace_mem).mem_total_family_iff _ z).trans
    ⟨fun ⟨_, w, hw, he⟩ ↦ ⟨w, ⟨(D.mem_span_cutFace p z.2 hw.1).1 hw.2,
        (dotForm_self w).symm.trans_lt hw.1⟩,
        (point_discPatches (D.atVertex p).eq_zero 0 (w, z.2)).symm.trans he⟩,
      fun ⟨w, ⟨h2, h4⟩, he⟩ ↦ ⟨⟨0, toList_colour_cutFace_length⟩, w,
        ⟨(dotForm_self w).trans_lt h4,
          (D.mem_span_cutFace p z.2 ((dotForm_self w).trans_lt h4)).2 h2⟩,
        (point_discPatches (c := (D.atVertex p).tilt) (D.atVertex p).eq_zero 0 (w, z.2)).trans he⟩⟩

/-- **The values of the top**: the reflected frames of the disc, with label zero. -/
theorem value_cornerCut (z : (D.cornerCut p).1.family.total) {w : Fin 2 → ℝ}
    (hw : w 0 ^ 2 + w 1 ^ 2 < 4)
    (he : reflectTimes 1 (discPoint (D.plane p) (D.tilt p) w) = z.1.1) :
    value (D.cornerCut p).1 z =
      (fun j ↦ reflectTimes 1 (discFrame (D.plane p) (D.tilt p) w j), 0) := by
  obtain ⟨w', ⟨h2, h4⟩, he'⟩ := (D.mem_total_cornerCut p z.1).1 z.2
  have hw' : (dotForm w' w' < 4) := (dotForm_self w').trans_lt h4
  obtain rfl : w' = w := ((isPlaced_discPatches (D.atVertex p).indep (D.atVertex p).eq_zero
    (D.atVertex p).tilt_le).inj (i := (0 : Fin 1)) (i' := (0 : Fin 1)) (s := z.1.2)
    hw' ((dotForm_self w).trans_lt hw) (LeftInverse.injective projLinear_inclLinear
      ((point_discPatches (c := (D.atVertex p).tilt) (D.atVertex p).eq_zero 0 (w', z.1.2)).trans
        ((he'.trans he.symm).trans (point_discPatches (c := (D.atVertex p).tilt)
          (D.atVertex p).eq_zero 0 (w, z.1.2)).symm)) :)).2
  refine (((D.atVertex p).isPlaced_patches cutFace_mem).value_labelled (tag := fun _ _ ↦ 0)
    (fun _ ↦ continuousOn_const) (ContinuousMap.id _) z
    (i := ⟨0, toList_colour_cutFace_length⟩) (u := w') ⟨hw', (D.mem_span_cutFace p _ hw').2 h2⟩
    ((point_discPatches (c := (D.atVertex p).tilt) (D.atVertex p).eq_zero 0 (w', z.1.2)).trans
      he')).trans ?_
  exact Prod.ext (funext fun j ↦
    inclLinear_deriv_discPatches (c := (D.atVertex p).tilt) (D.atVertex p).eq_zero 0 (w', z.1.2) j)
    rfl

section Comparison

open Bundle

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  minimumModObj minimumIsModHom rotMinimumModObj rotMinimumIsModHom

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q]
  (φ : C(Q, OrthonormalFrameB 2 E))
  (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)

/-- **A cut of a round disc read backwards is the top of the corner of its data and middle**,
paired with the point of the bundle over the disc. -/
theorem strNcToUpper_app_eq_cornerCut {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ ↦ ⦋2⦌)) _⦋0⦌} (h : IsCircleCut E k T)
    (q : (extComplex Q) _⦋0⦌)
    (hd : ∀ s, IsDiscData k.1.1 s (φ ((show C(ExtSimplex 0, Q) from q) s)) (D.plane p) (D.tilt p))
    (hmid : ∀ s, (T.1.1.1 (0 : Fin 2)).a (1 : Fin 3) s = D.low p ∧
      (T.1.1.1 (0 : Fin 2)).b (1 : Fin 3) s = D.high p) :
    ((strNcToUpper (Homeomorph.refl (OrthonormalFrameB 2 E)) fun _ _ ↦ rfl).app
        (lowIndex.obj cutIndex)).app (op ⦋0⦌) T =
      ((rotMinimumToClasses φ hφ).app (lowIndex.obj cutIndex)).app (op ⦋0⦌)
        (((vertexPairs (extComplex SO₂) minimumSub.toDiagram q).app _).app _ (D.cornerCut p)) := by
  refine (strNcToUpper_app_eq_of_roundCut φ hφ h q hd hmid (D.cornerCut p)
    (fun j s ↦ (D.intervals_cornerCut p s).1 j) (fun j s ↦ (D.intervals_cornerCut p s).2 j)
    (D.mem_total_cornerCut p) fun z w hw he ↦ D.value_cornerCut p z hw he).trans ?_
  refine congrArg (fun r ↦ ((rotMinimumToClasses φ hφ).app (lowIndex.obj cutIndex)).app (op ⦋0⦌)
    ((PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram (extComplex Q)
      (lowIndex.obj cutIndex)).app (op ⦋0⦌) (D.cornerCut p, r))) (Eq.symm ?_)
  rw [show ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    congrArg Quiver.Hom.op (Subsingleton.elim _ _), Functor.map_id_apply]

end Comparison

end CornerData

end CobordismProgram.Oriented

end
